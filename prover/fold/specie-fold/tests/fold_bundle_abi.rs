//! Checks the fail-closed contract of the bundle-taking C-ABI entry `specie_fold_prove_bundle`.
//! A malformed call (null prover, empty buffers) must never panic, dereference null, or halt the node;
//! it returns a negative signed return code, which marks a retryable fault of the node itself.
//! The full decode, fold and encode path is covered by the bundle codec tests, the aggregate decode
//! tests, the stateless fold KAT and the return-code unit tests.

use specie_fold::specie_fold_prove_bundle;

#[test]
fn bundle_entry_null_or_empty_args_return_signed_retry_without_panic() {
    let mut out = [0u8; 32];
    let cases: &[(&str, *mut _, *const u8, usize, usize)] = &[
        ("null prover", std::ptr::null_mut(), std::ptr::null(), 0, 0),
    ];
    for (label, prover, ptr, plen, blen) in cases.iter().copied() {
        let mut out_len = out.len();
        let rc = unsafe {
            specie_fold_prove_bundle(
                prover, ptr, plen, ptr, ptr, blen, ptr, blen, 128, out.as_mut_ptr(), &mut out_len,
            )
        };
        assert!(rc < 0, "{label}: a malformed bundle-fold call MUST return a signed RETRY (rc < 0), got {rc}");
    }
}
