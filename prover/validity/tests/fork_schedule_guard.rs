//! Checks every fork schedule the prover ships is well formed.
//!
//! A schedule must be non-empty, start at height 0, have strictly increasing activation heights
//! below SCHEDULE_HEIGHT_MAX, and never reuse a fork_id. The schedules are constants, so this test
//! covers them completely; the C++ side asserts the same at compile time.

use std::collections::HashSet;

use specie_prover::air::fork_domain_model::{schedule_is_well_formed, SCHEDULE_HEIGHT_MAX};
use specie_prover::signing_domain::{Network, TEST_SCHEDULE_WITH_ACTIVATION};

fn fully_well_formed(schedule: &[(u64, u32)]) -> Result<(), String> {
    schedule_is_well_formed(schedule).map_err(|e| e.to_string())?;
    let mut seen = HashSet::new();
    for &(_, fork_id) in schedule {
        if !seen.insert(fork_id) {
            return Err(format!("fork_id {fork_id} repeats"));
        }
    }
    Ok(())
}

#[test]
fn shipped_fork_schedules_are_well_formed() {
    for n in Network::ALL {
        assert_eq!(fully_well_formed(n.fork_schedule()), Ok(()), "{n}");
    }
    assert_eq!(fully_well_formed(TEST_SCHEDULE_WITH_ACTIVATION), Ok(()), "test activation schedule");
}

#[test]
fn malformed_schedules_are_rejected() {
    let bad: &[(&[(u64, u32)], &str)] = &[
        (&[], "empty"),
        (&[(1, 0)], "must begin at height 0"),
        (&[(0, 0), (0, 1)], "strictly increasing (equal)"),
        (&[(0, 0), (5, 1), (3, 2)], "strictly increasing (decreasing)"),
        (&[(0, 0), (SCHEDULE_HEIGHT_MAX, 1)], "domain"),
        (&[(0, 0), (100, 7), (200, 0)], "repeated fork_id 0"),
        (&[(0, 0), (100, 7), (200, 7)], "repeated fork_id 7"),
    ];
    for &(schedule, why) in bad {
        assert!(fully_well_formed(schedule).is_err(), "{why}");
    }
}
