//! Known-answer test for chain work: work(target) = floor(2^256 / (target + 1)) and its
//! accumulation over headers.
//! Chain selection uses this work value and the work AIR mirrors it.
use specie_prover::mmr::{add_work, work_from_target};

type H = [u8; 32];

fn hex(h: &H) -> String { h.iter().map(|b| format!("{:02x}", b)).collect() }

#[test]
fn work_from_target_kat() {
    let mut target = [0u8; 32];
    target[2] = 0x01;
    let w = work_from_target(&target);
    let mut want = [0u8; 32];
    want[24..32].copy_from_slice(&0x00ff_ffffu64.to_be_bytes());
    assert_eq!(hex(&w), hex(&want), "work(2^232) == 0xFFFFFF");
    let c = add_work(&add_work(&add_work(&[0u8; 32], &w), &w), &w);
    let mut want3 = [0u8; 32];
    want3[24..32].copy_from_slice(&(0x00ff_ffffu64 * 3).to_be_bytes());
    assert_eq!(hex(&c), hex(&want3), "cum_work of 3 equal-work headers");
}
