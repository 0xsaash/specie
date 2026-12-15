// Probe crate for the coinbase prefix of the producer-body decoder in tx_wire.
// It holds that prefix in the form production writes it and in a form Aeneas can translate to Lean.
// Two rewrites are needed: Aeneas rejects early returns inside loops, so the coinbase loop becomes
// a recursive helper; and its Lean library has no model of Iterator::map or sum, so the amount sum
// becomes an explicit recursion. The tail (matured, txs, releases, witnesses) is omitted because the
// Lean model takes it as a `tail` parameter. Kani harnesses check that each rewrite behaves like
// the original.
pub const A_MAX: u64 = (1u64 << 32) - 1;
/// Production `state_machine::MAXCB`. Emission is capped at `MAXCB * A_MAX`.
pub const MAXCB: usize = 2;
pub const WORD_BYTES: usize = 48;

pub enum TxError { Short }

pub struct Cur<'a> { pub b: &'a [u8], pub i: usize }

impl<'a> Cur<'a> {
    pub fn take(&mut self, n: usize) -> Result<&'a [u8], TxError> {
        if self.i + n > self.b.len() { return Err(TxError::Short); }
        let s = &self.b[self.i..self.i + n];
        self.i += n;
        Ok(s)
    }
    pub fn u8(&mut self) -> Result<u8, TxError> { Ok(self.take(1)?[0]) }
    pub fn u64(&mut self) -> Result<u64, TxError> {
        Ok(u64::from_le_bytes(self.take(8)?.try_into().unwrap()))
    }
    pub fn word(&mut self) -> Result<[u8; WORD_BYTES], TxError> {
        Ok(self.take(WORD_BYTES)?.try_into().unwrap())
    }
}

pub type Pair = (u64, [u8; WORD_BYTES]);

/// The coinbase prefix as production writes it; Kani compares it with `prefix_rec`.
pub fn prefix_loop(bytes: &[u8]) -> Option<(u64, Vec<Pair>)> {
    let mut c = Cur { b: bytes, i: 0 };
    let emission = c.u64().ok()?;
    if emission > (MAXCB as u64) * A_MAX { return None; }
    let n_cb = c.u8().ok()? as usize;
    let mut coinbase = Vec::with_capacity(n_cb);
    for _ in 0..n_cb {
        let amount = c.u64().ok()?;
        if amount > A_MAX { return None; }
        coinbase.push((amount, c.word().ok()?));
    }
    if emission as u128 != coinbase.iter().map(|(a, _)| *a as u128).sum::<u128>() { return None; }
    Some((emission, coinbase))
}

/// Rewrite 1: the count-bounded coinbase loop with its two early exits, as recursion.
fn parse_coinbase_items(c: &mut Cur, remaining: usize, v: &mut Vec<Pair>) -> Option<()> {
    if remaining == 0 { return Some(()); }
    let amount = c.u64().ok()?;
    if amount > A_MAX { return None; }
    let w = c.word().ok()?;
    v.push((amount, w));
    parse_coinbase_items(c, remaining - 1, v)
}

/// Rewrite 2: the u128 amount sum without iterator adapters.
fn sum_amounts(v: &[Pair], i: usize, acc: u128) -> u128 {
    if i >= v.len() { return acc; }
    sum_amounts(v, i + 1, acc + v[i].0 as u128)
}

/// The rewritten prefix, in the form Aeneas translates.
pub fn prefix_rec(bytes: &[u8]) -> Option<(u64, Vec<Pair>)> {
    let mut c = Cur { b: bytes, i: 0 };
    let emission = c.u64().ok()?;
    if emission > (MAXCB as u64) * A_MAX { return None; }
    let n_cb = c.u8().ok()? as usize;
    let mut coinbase = Vec::new();
    parse_coinbase_items(&mut c, n_cb, &mut coinbase)?;
    if emission as u128 != sum_amounts(&coinbase, 0, 0) { return None; }
    Some((emission, coinbase))
}

#[cfg(kani)]
mod verification {
    use super::*;

    macro_rules! at_len {
        ($name:ident, $len:expr) => {
            #[kani::proof]
            #[kani::unwind(64)]
            fn $name() {
                let raw: [u8; 66] = kani::any();
                // Count byte bound: an unbounded u8 count prevents discharging the unwinding assertion.
                kani::assume(raw[8] <= 3);
                let bytes = &raw[..$len];
                let old = prefix_loop(bytes);
                let new = prefix_rec(bytes);
                assert_eq!(old.is_some(), new.is_some());
                if let (Some((e1, v1)), Some((e2, v2))) = (old, new) {
                    assert_eq!(e1, e2);
                    assert_eq!(v1.len(), v2.len());
                    let mut k = 0usize;
                    while k < v1.len() {
                        assert_eq!(v1[k].0, v2[k].0);
                        assert_eq!(v1[k].1, v2[k].1);
                        k += 1;
                    }
                }
            }
        };
    }

    at_len!(eq_len_0, 0);
    at_len!(eq_len_7, 7);
    at_len!(eq_len_8, 8);
    at_len!(eq_len_9, 9);
    at_len!(eq_len_16, 16);
    at_len!(eq_len_17, 17);
    at_len!(eq_len_64, 64);
    at_len!(eq_len_65, 65);
    at_len!(eq_len_66, 66);

    /// Production accepts emission in (A_MAX, MAXCB * A_MAX]. Concrete case: two A_MAX
    /// coinbase items, emission = MAXCB * A_MAX.
    #[kani::proof]
    #[kani::unwind(64)]
    fn emission_at_maxcb_amax_accepted() {
        const N: usize = 9 + 2 * 56;
        let mut raw = [0u8; N];
        let emission: u64 = (MAXCB as u64) * A_MAX;
        raw[..8].copy_from_slice(&emission.to_le_bytes());
        raw[8] = 2;
        raw[9..17].copy_from_slice(&A_MAX.to_le_bytes());
        raw[65..73].copy_from_slice(&A_MAX.to_le_bytes());
        let old = prefix_loop(&raw);
        let new = prefix_rec(&raw);
        assert!(old.is_some());
        assert!(new.is_some());
        assert_eq!(old.as_ref().unwrap().0, emission);
        assert_eq!(new.as_ref().unwrap().0, emission);
    }
}
