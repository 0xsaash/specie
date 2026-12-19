//! Fold failure taxonomy: a typed reason and signed return code for every fold failure.
//!
//! A failed fold carries a `FoldFailReason` instead of a bare `None`, so the node and operator can
//! tell a re-encodable fault from a genuine disagreement. The sign of the code is the contract:
//! `0` commits, `rc < 0` retries without halting, `rc > 0` is a permanent halt.
//! These types are internal. The live `specie_fold_prove` opcode keeps its positive-only codes
//! (`live_opcode_rc`), and the signed table applies to the bundle-taking entry.

use crate::bundle::BundleDecodeError;

/// What the node does with a fold result: commit, retry, or halt.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FoldDisposition {
    Commit,
    Retry(RetryKind),
    Halt,
}

/// Which release check failed when the native public-input gate rejects a release.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ReleasePiSub {
    PiMismatch,
    InvalidBurnProof,
    ParamSelfCert,
}

/// Which header or previous-aggregate canonicity precondition failed.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum HeaderCanonSub {
    Pow,
    HashPrev,
    RingQEntry,
    BridgeRoot,
}

/// Which duplicated consensus rule rejected a block during body/screen parsing.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RuleScreenSub {
    LoadClassInvalid,
    MaturedCountMismatch,
    TxDigestFailed,
    SignatureInvalid,
    CapacityClassExceeded,
    CoinbaseCountOutOfRange,
    BridgeOpCeilingExceeded,
    ReleaseAtRampHeight,
}

/// How a retry must be re-issued: with different bytes, or as the identical request.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RetryKind {
    Reconcile,
    Identical,
}

/// Which fold weld or stage failed, each family mapping to a distinct signed code.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum FoldFailReason {
    BundleDecode(BundleDecodeError),
    SRootMismatch,
    StaleRegNull,
    ReleasePiGate(ReleasePiSub),
    StateRootUnreachable,
    HeaderCanonUnmet(HeaderCanonSub),
    BindingFailed,
    ProveFailedDeterministic,
    BlockTraceUnsatisfiable { row: u32 },
    BlockWrapOodMismatch,
    RuleScreenDisagreement(RuleScreenSub),
    ProveFailedTransient,
}

impl FoldFailReason {
    /// Classifies the failure as commit, retry (with kind) or halt.
    pub fn disposition(&self) -> FoldDisposition {
        match self {
            FoldFailReason::BundleDecode(_) => FoldDisposition::Retry(RetryKind::Reconcile),
            FoldFailReason::ProveFailedTransient => FoldDisposition::Retry(RetryKind::Identical),
            FoldFailReason::SRootMismatch
            | FoldFailReason::StaleRegNull
            | FoldFailReason::ReleasePiGate(_)
            | FoldFailReason::StateRootUnreachable
            | FoldFailReason::HeaderCanonUnmet(_)
            | FoldFailReason::BindingFailed
            | FoldFailReason::ProveFailedDeterministic
            | FoldFailReason::BlockTraceUnsatisfiable { .. }
            | FoldFailReason::BlockWrapOodMismatch
            | FoldFailReason::RuleScreenDisagreement(_) => FoldDisposition::Halt,
        }
    }

    /// Returns the signed return code for this failure family.
    pub fn signed_rc(&self) -> i32 {
        match self {
            FoldFailReason::BundleDecode(_) => -10,
            FoldFailReason::ProveFailedTransient => -11,
            FoldFailReason::SRootMismatch => 10,
            FoldFailReason::StaleRegNull => 11,
            FoldFailReason::ReleasePiGate(_) => 12,
            FoldFailReason::StateRootUnreachable => 13,
            FoldFailReason::BindingFailed => 14,
            FoldFailReason::ProveFailedDeterministic => 15,
            FoldFailReason::HeaderCanonUnmet(_) => 16,
            FoldFailReason::BlockTraceUnsatisfiable { .. } => 17,
            FoldFailReason::BlockWrapOodMismatch => 18,
            FoldFailReason::RuleScreenDisagreement(_) => 19,
        }
    }
}

/// Positive-only return codes of the live `specie_fold_prove` opcode.
pub mod live_opcode_rc {
    pub const MALFORMED: i32 = 2;
    pub const CLASS_OR_AGG_DECODE: i32 = 3;
    pub const PROVE_OR_PANIC: i32 = 4;
    pub const STATEROOT_WELD: i32 = 5;
    pub const OUTPUT_BUFFER_SMALL: i32 = 6;
    pub const POISONED: i32 = 7;
}

/// True when a Plonky2 `prove` error is a randomized permutation-argument retry exhaustion.
#[macro_export]
macro_rules! is_transient_prover_err {
    ($err:expr) => {
        $err.downcast_ref::<plonky2::plonk::prover::ProverError>()
            .is_some_and(|pe| matches!(pe, plonky2::plonk::prover::ProverError::TooManyPermArgFailures))
    };
}

impl From<crate::prove::ProveError> for FoldFailReason {
    fn from(e: crate::prove::ProveError) -> Self {
        use crate::prove::ProveError as PE;
        match e {
            PE::BindingFailed => FoldFailReason::BindingFailed,
            PE::StaleBridgeAgg => FoldFailReason::StaleRegNull,
            PE::ProveFailedTransient => FoldFailReason::ProveFailedTransient,
            PE::ClassOutOfRange | PE::BaseFoldMismatch | PE::MissingGenesis | PE::ProveFailed
            | PE::ParentTripleMismatch | PE::UnpinnedGenesis | PE::NetworkMismatch
            | PE::BlockNetworkMismatch => {
                FoldFailReason::ProveFailedDeterministic
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn every_bundle_decode_subreason_is_retry_reconcile_negative() {
        fn _exhaustive(e: &BundleDecodeError) {
            match e {
                BundleDecodeError::TooLarge
                | BundleDecodeError::BadMagic
                | BundleDecodeError::BadVersion
                | BundleDecodeError::StateDepthMismatch
                | BundleDecodeError::RingDepthMismatch
                | BundleDecodeError::CountExceedsBound
                | BundleDecodeError::BadFlag
                | BundleDecodeError::BadBridgeTag
                | BundleDecodeError::BridgeWitnessMismatch
                | BundleDecodeError::TrailingBytes
                | BundleDecodeError::Truncated
                | BundleDecodeError::NonCanonical => {}
            }
        }
        let subs = [
            BundleDecodeError::TooLarge,
            BundleDecodeError::BadMagic,
            BundleDecodeError::BadVersion,
            BundleDecodeError::StateDepthMismatch,
            BundleDecodeError::RingDepthMismatch,
            BundleDecodeError::CountExceedsBound,
            BundleDecodeError::BadFlag,
            BundleDecodeError::BadBridgeTag,
            BundleDecodeError::BridgeWitnessMismatch,
            BundleDecodeError::TrailingBytes,
            BundleDecodeError::Truncated,
            BundleDecodeError::NonCanonical,
        ];
        for sub in subs {
            let r = FoldFailReason::BundleDecode(sub);
            assert_eq!(r.disposition(), FoldDisposition::Retry(RetryKind::Reconcile), "{sub:?} must reconcile");
            assert!(r.signed_rc() < 0, "{sub:?} must be rc < 0, got {}", r.signed_rc());
        }
    }

    #[test]
    fn prove_failed_transient_maps_to_identical_retry_minus_11() {
        let r = FoldFailReason::from(crate::prove::ProveError::ProveFailedTransient);
        assert_eq!(r, FoldFailReason::ProveFailedTransient);
        assert_eq!(r.disposition(), FoldDisposition::Retry(RetryKind::Identical));
        assert_eq!(r.signed_rc(), -11);

        let det = FoldFailReason::from(crate::prove::ProveError::ProveFailed);
        assert_eq!(det, FoldFailReason::ProveFailedDeterministic);
        assert_eq!(det.disposition(), FoldDisposition::Halt);
        assert_eq!(det.signed_rc(), 15);
    }

    #[test]
    fn transient_prove_is_retry_identical_negative() {
        let r = FoldFailReason::ProveFailedTransient;
        assert_eq!(r.disposition(), FoldDisposition::Retry(RetryKind::Identical));
        assert!(r.signed_rc() < 0);
    }

    #[test]
    fn disagreement_reasons_halt_positive() {
        let halts = [
            FoldFailReason::SRootMismatch,
            FoldFailReason::StaleRegNull,
            FoldFailReason::ReleasePiGate(ReleasePiSub::PiMismatch),
            FoldFailReason::StateRootUnreachable,
            FoldFailReason::HeaderCanonUnmet(HeaderCanonSub::Pow),
            FoldFailReason::BindingFailed,
            FoldFailReason::ProveFailedDeterministic,
            FoldFailReason::BlockTraceUnsatisfiable { row: 49 },
            FoldFailReason::BlockWrapOodMismatch,
            FoldFailReason::RuleScreenDisagreement(RuleScreenSub::SignatureInvalid),
            FoldFailReason::RuleScreenDisagreement(RuleScreenSub::LoadClassInvalid),
            FoldFailReason::RuleScreenDisagreement(RuleScreenSub::MaturedCountMismatch),
            FoldFailReason::RuleScreenDisagreement(RuleScreenSub::TxDigestFailed),
            FoldFailReason::RuleScreenDisagreement(RuleScreenSub::CapacityClassExceeded),
            FoldFailReason::RuleScreenDisagreement(RuleScreenSub::CoinbaseCountOutOfRange),
            FoldFailReason::RuleScreenDisagreement(RuleScreenSub::BridgeOpCeilingExceeded),
            FoldFailReason::RuleScreenDisagreement(RuleScreenSub::ReleaseAtRampHeight),
        ];
        for r in halts {
            assert_eq!(r.disposition(), FoldDisposition::Halt, "{r:?} must halt");
            assert!(r.signed_rc() > 0, "{r:?} must be rc > 0, got {}", r.signed_rc());
        }
    }

    #[test]
    fn signed_rc_is_distinct_per_family() {
        let all = [
            FoldFailReason::BundleDecode(BundleDecodeError::Truncated),
            FoldFailReason::ProveFailedTransient,
            FoldFailReason::SRootMismatch,
            FoldFailReason::StaleRegNull,
            FoldFailReason::ReleasePiGate(ReleasePiSub::PiMismatch),
            FoldFailReason::StateRootUnreachable,
            FoldFailReason::BindingFailed,
            FoldFailReason::ProveFailedDeterministic,
            FoldFailReason::HeaderCanonUnmet(HeaderCanonSub::Pow),
            FoldFailReason::BlockTraceUnsatisfiable { row: 0 },
            FoldFailReason::BlockWrapOodMismatch,
            FoldFailReason::RuleScreenDisagreement(RuleScreenSub::SignatureInvalid),
        ];
        let mut codes: Vec<i32> = all.iter().map(|r| r.signed_rc()).collect();
        let n = codes.len();
        codes.sort_unstable();
        codes.dedup();
        assert_eq!(codes.len(), n, "signed_rc values collide across families");
    }

    #[test]
    fn bundle_decode_carries_the_subreason() {
        let a = FoldFailReason::BundleDecode(BundleDecodeError::BadVersion);
        let b = FoldFailReason::BundleDecode(BundleDecodeError::TooLarge);
        assert_ne!(a, b);
    }

    #[test]
    fn release_pi_gate_carries_its_triage_subreason() {
        let subs = [ReleasePiSub::PiMismatch, ReleasePiSub::InvalidBurnProof, ReleasePiSub::ParamSelfCert];
        for s in subs {
            let r = FoldFailReason::ReleasePiGate(s);
            assert_eq!(r.disposition(), FoldDisposition::Halt);
            assert_eq!(r.signed_rc(), 12);
        }
        assert_ne!(
            FoldFailReason::ReleasePiGate(ReleasePiSub::PiMismatch),
            FoldFailReason::ReleasePiGate(ReleasePiSub::ParamSelfCert)
        );
    }

    #[test]
    fn every_prove_error_maps_into_the_taxonomy_and_halts() {
        use crate::prove::ProveError as PE;
        for e in [PE::ClassOutOfRange, PE::BaseFoldMismatch, PE::MissingGenesis, PE::ProveFailed, PE::BindingFailed, PE::StaleBridgeAgg] {
            let r: FoldFailReason = e.into();
            assert_eq!(r.disposition(), FoldDisposition::Halt, "{e:?} must HALT");
            assert!(r.signed_rc() > 0);
        }
    }

    #[test]
    fn live_opcode_codes_are_the_pinned_positive_set() {
        use live_opcode_rc::*;
        let live = [MALFORMED, CLASS_OR_AGG_DECODE, PROVE_OR_PANIC, STATEROOT_WELD, OUTPUT_BUFFER_SMALL, POISONED];
        assert_eq!(live, [2, 3, 4, 5, 6, 7], "the live opcode rc codes changed — that breaks every current producer");
        assert!(live.iter().all(|&c| c > 0), "the live opcode is POSITIVE-ONLY");
        let signed = [
            FoldFailReason::BundleDecode(BundleDecodeError::Truncated),
            FoldFailReason::ProveFailedTransient,
            FoldFailReason::SRootMismatch,
            FoldFailReason::StaleRegNull,
            FoldFailReason::ReleasePiGate(ReleasePiSub::PiMismatch),
            FoldFailReason::StateRootUnreachable,
            FoldFailReason::BindingFailed,
            FoldFailReason::ProveFailedDeterministic,
            FoldFailReason::HeaderCanonUnmet(HeaderCanonSub::Pow),
            FoldFailReason::BlockTraceUnsatisfiable { row: 0 },
            FoldFailReason::BlockWrapOodMismatch,
            FoldFailReason::RuleScreenDisagreement(RuleScreenSub::SignatureInvalid),
        ];
        for r in signed {
            assert!(!live.contains(&r.signed_rc().abs()), "{r:?} signed rc collides with a live opcode code");
        }
    }

    #[test]
    fn rule_screen_carries_its_triage_subreason() {
        let subs = [
            RuleScreenSub::LoadClassInvalid,
            RuleScreenSub::MaturedCountMismatch,
            RuleScreenSub::TxDigestFailed,
            RuleScreenSub::SignatureInvalid,
            RuleScreenSub::CapacityClassExceeded,
            RuleScreenSub::CoinbaseCountOutOfRange,
            RuleScreenSub::BridgeOpCeilingExceeded,
            RuleScreenSub::ReleaseAtRampHeight,
        ];
        for s in subs {
            let r = FoldFailReason::RuleScreenDisagreement(s);
            assert_eq!(r.disposition(), FoldDisposition::Halt);
            assert_eq!(r.signed_rc(), 19);
        }
        assert_ne!(
            FoldFailReason::RuleScreenDisagreement(RuleScreenSub::SignatureInvalid),
            FoldFailReason::RuleScreenDisagreement(RuleScreenSub::CapacityClassExceeded)
        );
    }

    #[test]
    fn header_canon_carries_its_triage_subreason() {
        let subs = [HeaderCanonSub::Pow, HeaderCanonSub::HashPrev, HeaderCanonSub::RingQEntry, HeaderCanonSub::BridgeRoot];
        for s in subs {
            let r = FoldFailReason::HeaderCanonUnmet(s);
            assert_eq!(r.disposition(), FoldDisposition::Halt);
            assert_eq!(r.signed_rc(), 16);
        }
        assert_ne!(
            FoldFailReason::HeaderCanonUnmet(HeaderCanonSub::Pow),
            FoldFailReason::HeaderCanonUnmet(HeaderCanonSub::HashPrev)
        );
    }
}
