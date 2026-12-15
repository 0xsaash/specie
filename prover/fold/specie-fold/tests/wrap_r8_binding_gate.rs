//! Source-level gate: the in-circuit verifier's AIR constraint fold (R8) reads the same at-zeta
//! openings that the FRI reduced opening binds.
//! The verifier witnesses each opening once and feeds it to the reduced opening (via `ro_ranges`) and
//! to the constraint fold (via `EvalEnv`). If R8 read its own copy, honest proofs would still pass
//! and forged openings would still be rejected through the reduced opening, so no proving test can
//! tell. This gate reads `verify_membership_block_proof_with_pi` from the compiled-in source and
//! requires each R8 input to be a clone of the matching `ro_ranges` entry, the quotient to come from
//! `quotient_chunks_t`, each name to be bound exactly once, and `EvalEnv` to take the inputs by name.
//! `the_binding_check_refuses_each_mutation` checks the gate itself: every mutation giving R8 a
//! different set of targets must be refused. A further test checks the forgery seams are feature-gated.

mod common;

const WRAP: &str = include_str!("../src/wrap.rs");
const ANCHOR: &str = "pub fn verify_membership_block_proof_with_pi(";
const R8_INPUTS: [&str; 4] = ["main_local", "main_next", "preprocessed_local", "preprocessed_next"];

fn verifier_body(src: &str) -> String {
    let a = src.find(ANCHOR).expect("the in-circuit verifier is present");
    let b = src[a + ANCHOR.len()..].find("\npub fn ").map_or(src.len(), |e| a + ANCHOR.len() + e);
    src[a..b].lines().map(|l| l.split("//").next().unwrap_or("")).collect::<Vec<_>>().join("\n")
}

fn compact(s: &str) -> String {
    s.chars().filter(|c| !c.is_whitespace()).collect()
}

/// Returns the identifiers of the `ro_ranges` array entries, in order.
fn ro_range_targets(body: &str) -> Result<Vec<String>, String> {
    let a = body.find("let ro_ranges").ok_or("no `ro_ranges` in the verifier")?;
    let open = a + body[a..].find("= [").ok_or("`ro_ranges` is not an array literal")? + 3;
    let close = open + body[open..].find("];").ok_or("unterminated `ro_ranges`")?;
    Ok(compact(&body[open..close])
        .split("(&")
        .skip(1)
        .map(|e| e.split(',').next().unwrap_or("").to_string())
        .collect())
}

/// Returns the right-hand side of the single `let` binding of `name`, or an error naming the problem.
fn sole_binding(body: &str, name: &str) -> Result<String, String> {
    let c = compact(body);
    let starts: Vec<usize> = c
        .match_indices(&format!("let{name}"))
        .map(|(i, _)| i)
        .filter(|&i| {
            let after = &c[i + 3 + name.len()..];
            after.starts_with(':') || after.starts_with('=')
        })
        .collect();
    match starts.len() {
        1 => {
            let rest = &c[starts[0]..];
            let eq = rest.find('=').ok_or(format!("`{name}` has no initializer"))?;
            let end = rest.find(';').ok_or(format!("`{name}` binding is unterminated"))?;
            Ok(rest[eq + 1..end].to_string())
        }
        0 => Err(format!("`{name}` is not bound in the verifier")),
        n => Err(format!("`{name}` is bound {n} times; a later binding could hand wrap-binding another copy")),
    }
}

fn check(src: &str) -> Result<(), String> {
    let body = verifier_body(src);
    let ranges = ro_range_targets(&body)?;
    if ranges.len() != 5 {
        return Err(format!("`ro_ranges` has {} entries, expected 5", ranges.len()));
    }
    for (i, input) in R8_INPUTS.iter().enumerate() {
        let rhs = sole_binding(&body, input)?;
        let want = format!("{}.clone()", ranges[i]);
        if rhs != want {
            return Err(format!("wrap-binding input `{input}` is `{rhs}`, not `{want}` (ro_ranges entry {i})"));
        }
        sole_binding(&body, &ranges[i])?;
    }
    if ranges[4] != "quotient_flat_t" || !sole_binding(&body, "quotient_flat_t")?.starts_with("quotient_chunks_t.iter()") {
        return Err("the reduced opening's quotient range is not flattened from `quotient_chunks_t`".into());
    }
    sole_binding(&body, "quotient_chunks_t")?;
    if !compact(&body).contains("for(ch_i,ch_t)inquotient_chunks_t.iter().enumerate()") {
        return Err("the quotient is not recombined from `quotient_chunks_t`".into());
    }
    let c = compact(&body);
    let env = c.find("letenv=EvalEnv{").ok_or("no `EvalEnv` construction")?;
    let env_end = env + c[env..].find('}').ok_or("unterminated `EvalEnv`")?;
    for input in R8_INPUTS {
        let fields = &c[env..env_end];
        if !fields.contains(&format!("{{{input},")) && !fields.contains(&format!(",{input},")) {
            return Err(format!("`EvalEnv` does not take `{input}` by name"));
        }
    }
    Ok(())
}

#[test]
fn r8_reads_the_reduced_openings_targets() {
    if let Err(e) = check(WRAP) {
        panic!("{}: wrap-binding and the FRI reduced opening do not read one set of ζ-opening targets — {e}", common::KILL_EVIDENCE);
    }
}

#[test]
fn the_binding_check_refuses_each_mutation() {
    let ty = "Vec<SubextTarget<D_INNER>>";
    let wit = "wit_subext";
    let m_local = format!("let main_local: {ty} = trace_local_t.clone();");
    let m_next = format!("let main_next: {ty} = trace_next_t.clone();");
    let p_local = format!("let preprocessed_local: {ty} = preprocessed_local_t.clone();");
    let unbound = format!("let main_local: {ty} = ov.trace_local.iter().map(|&e| {wit}(builder, pw, e)).collect();");
    let p_unbound = format!("let preprocessed_local: {ty} = ov.preprocessed_local.iter().map(|&e| {wit}(builder, pw, e)).collect();");
    let rebound = format!("let trace_local_t: {ty} = ov.trace_local.iter().map(|&e| {wit}(builder, pw, e)).collect();\n    let main_local: {ty} = trace_local_t.clone();");
    let m_next_from_local = format!("let main_next: {ty} = trace_local_t.clone();");
    let q_unbound = format!("for (ch_i, ch_t) in ov.quotient_chunks.iter().map(|ch| ch.iter().map(|&e| {wit}(builder, pw, e)).collect::<Vec<_>>()).collect::<Vec<_>>().iter().enumerate() {{");
    let mutations: &[(&str, &str, &str)] = &[
        ("wrap-binding local openings from an unbound copy", &m_local, &unbound),
        ("wrap-binding next-row openings from the local row", &m_next, &m_next_from_local),
        ("wrap-binding preprocessed openings from an unbound copy", &p_local, &p_unbound),
        ("trace openings re-bound between the two readers", &m_local, &rebound),
        ("reduced opening ranges reordered",
         "(&trace_local_t, false),\n        (&trace_next_t, true),",
         "(&trace_next_t, false),\n        (&trace_local_t, true),"),
        ("quotient from an unbound copy",
         "for (ch_i, ch_t) in quotient_chunks_t.iter().enumerate() {", &q_unbound),
    ];
    if let Err(e) = check(WRAP) {
        println!("the verifier source is already refused ({e}); r8_reads_the_reduced_openings_targets reports it");
        return;
    }
    for (what, find, repl) in mutations {
        assert_eq!(WRAP.matches(find).count(), 1, "mutation `{what}`: its anchor must occur exactly once");
        let mutated = WRAP.replacen(find, repl, 1);
        let got = check(&mutated);
        assert!(got.is_err(), "mutation `{what}` was NOT refused by the binding check");
        println!("refused — {what}: {}", got.unwrap_err());
    }
}

/// Checks the final-polynomial forgery seams are absent from production builds (feature-gated).
#[test]
fn the_final_polynomial_forge_seams_are_feature_gated() {
    const FRI_PROVER: &str = include_str!("../../../validity/vendor/plonky3/fri/src/prover.rs");
    const NATIVE: &str = include_str!("../src/native.rs");
    let preceded_by = |src: &str, line: &str, gate: &str| -> bool {
        let lines: Vec<&str> = src.lines().map(str::trim).collect();
        let hits: Vec<usize> = lines.iter().enumerate().filter(|(_, l)| l.starts_with(line)).map(|(i, _)| i).collect();
        hits.len() == 1 && hits[0] > 0 && lines[hits[0] - 1] == gate
    };
    let forge = "#[cfg(feature = \"test-forge\")]";
    assert!(preceded_by(FRI_PROVER, "let final_poly = final_poly + Challenge::from_canonical_u32(", forge),
        "the final-polynomial shift must be the single line directly under `{forge}`");
    assert!(preceded_by(FRI_PROVER, "std::thread_local! {", forge), "the forge thread-local must be under `{forge}`");
    assert_eq!(FRI_PROVER.matches("FORGE_FINAL_POLY_DELTA").count(), 2, "the forge delta is declared once and read once");
    let seams = "#[cfg(feature = \"test-seams\")]";
    assert!(preceded_by(NATIVE, "thread_local! {", seams), "the native skip flag must be under `{seams}`");
    assert!(NATIVE.contains("#[cfg(not(feature = \"test-seams\"))]\n    {\n        false\n    }"),
        "without `test-seams` the native skip must be the constant false");
}
