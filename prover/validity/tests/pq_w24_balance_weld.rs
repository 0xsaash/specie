//! Gate for the in-circuit registry balance-arithmetic and underflow weld (`air::balance_weld24`).
//! Honest credits and debits verify. An over-credit (bal_new not equal to bal_old +/- amount) and a
//! debit that underflows the reserve cannot be proven. Releases (debits) are bounded by
//! MAX_RELEASE_AMOUNT; credits (locks) are not. Run with `--release`.

mod common;
use rand::rngs::SmallRng;
use rand::{RngExt, SeedableRng};
use specie_prover::air::balance_weld24 as bw;

fn verifies(bal_old: u64, bal_new: u64, amount: u64, is_debit: bool) -> common::Outcome {
    let air = bw::BalanceWeld24Air;
    let pis = bw::public_inputs(bal_old, bal_new, amount, is_debit);
    let trace = bw::build_trace(bal_old, bal_new, amount, is_debit, 2);
    common::constraint_outcome(&air, &trace, &pis)
}

#[test]
fn balance_weld_credit_debit_and_underflow() {
    common::assert_proves("honest credit bal+amt=new must verify", verifies(100_000, 150_000, 50_000, false));
    common::assert_proves("honest debit new+amt=old must verify", verifies(150_000, 100_000, 50_000, true));
    common::assert_proves("exact-drain debit must verify", verifies(50_000, 0, 50_000, true));

    common::assert_constraint_rejected("over-credit must be UNPROVABLE", verifies(100_000, 100_000 + 1_000_000_000_000, 50_000, false));
    common::assert_constraint_rejected("credit mismatch must be UNPROVABLE", verifies(100_000, 120_000, 50_000, false));

    common::assert_constraint_rejected("underflow debit (claim 0) must be UNPROVABLE", verifies(100, 0, 50_000, true));
    common::assert_constraint_rejected("underflow debit (wrap) must be UNPROVABLE", verifies(100, 100u64.wrapping_sub(50_000), 50_000, true));

    // The cap applies to the debit direction only; a credit over the cap must still verify,
    // or the cap would silently bound how much reserve a chain can lock in.
    const CAP: u64 = specie_prover::state_machine::MAX_RELEASE_AMOUNT;
    common::assert_proves("a debit of exactly MAX_RELEASE_AMOUNT must verify", verifies(CAP, 0, CAP, true));
    common::assert_constraint_rejected("a debit ONE UNIT over the cap must be UNPROVABLE", verifies(CAP + 1, 0, CAP + 1, true));
    common::assert_proves("a CREDIT over the cap must still verify — releases are capped, locks are not", verifies(0, CAP + 1, CAP + 1, false));
    common::assert_constraint_rejected(
        "an over-cap debit must be UNPROVABLE even with a reserve that covers it",
        verifies(u32::MAX as u64, u32::MAX as u64 - (CAP + 1), CAP + 1, true),
    );

    let mut r = SmallRng::seed_from_u64(0xBA_1A_0CE);
    for _ in 0..30 {
        let amount = (r.random::<u32>() as u64) & 0xffff_ffff;
        let bal_old = r.random::<u64>() >> 1;
        let bal_new = bal_old + amount;
        common::assert_proves("random credit must verify", verifies(bal_old, bal_new, amount, false));
        let d_amount = amount % (CAP + 1);
        let d_old = bal_old + d_amount;
        common::assert_proves("random in-cap debit must verify", verifies(d_old, bal_old, d_amount, true));
        common::assert_constraint_rejected("a debit past the cap must be UNPROVABLE", verifies(d_old, bal_old, d_amount + CAP + 1, true));
        common::assert_constraint_rejected("credit off-by-one must be UNPROVABLE", verifies(bal_old, bal_new.wrapping_add(1), amount, false));
    }
}
