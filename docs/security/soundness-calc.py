"""Component estimates for the Specie soundness study.

Run python3 docs/security/soundness-calc.py using the Python standard library.
Reproduces every FRI, permutation, digest-collision and leading-term extraction
exponent reported in docs/papers/specie-soundness-analysis.tex for the launch
profile and the implemented Cat-1, Cat-3 and Cat-5 target parameter sets, and the
deployed verifier profile quoted in docs/papers/specie-security.tex.
"""

from math import ceil, log2, sqrt

P = 2**31 - 2**24 + 1            # KoalaBear base field
D = 8                            # Cat-1 / Cat-3 challenge-field degree
FIELD_BITS = D * log2(P)         # ~247.91
ROUTED_WIRES = 64                # Cat-1 permutation argument width


def folding_and_query(rate_bits, num_queries, pow_bits, log_domain, arity_bits,
                      final_poly_bits, m, M, gap_factor, extension_degree=D):
    """Partial FRI model parameterised for any arity and extension degree.

    Returns (query_term_bits, fold_term_bits), classical. M=7 at the pre-fold
    domain length upper-bounds soundcalc's (arity - 1) at the reduced length
    for arities 2 and 4.
    """
    rho = 2.0 ** -rate_bits
    s = sqrt(rho)
    eta = s / (gap_factor * m)
    gamma = 1.0 - s - eta
    t = m + 0.5

    rounds = []
    cur = log_domain
    dbits = log_domain - rate_bits
    while dbits > final_poly_bits:
        rounds.append(cur)
        cur -= arity_bits
        dbits -= arity_bits
    fold_errs = []
    for log_n in rounds:
        n = 2.0 ** log_n
        e = M * (((2 * t**5 + 3 * t * gamma * rho) * n) / (3 * rho**1.5) + t / s) / (P**extension_degree)
        fold_errs.append(e)
    fold_err = max(fold_errs) if fold_errs else 0.0

    N = 2 ** log_domain
    grind = 2.0 ** (31 - pow_bits) / P
    bias = ceil(P / N) * N / P
    query_err = grind * ((s + eta) * bias) ** num_queries

    q_bits = -log2(query_err)
    f_bits = -log2(fold_err) if fold_err > 0 else float("inf")
    return q_bits, f_bits


def best_partial(cfg, gap_factor=2):
    best = None
    m = 3
    while True:
        q, f = folding_and_query(m=m, gap_factor=gap_factor, **cfg)
        score = min(q, f)
        if best is None or score > best[0]:
            best = (score, m, q, f)
        if f <= q:
            break
        m += 1
    return best


def permutation_term(log_rows, reps, routed_wires=ROUTED_WIRES, extension_degree=1):
    """PLONK grand-product soundness, CLASSICAL bits.

    Base-field reps use extension_degree=1; Cat-5 Design-A uses
    extension_degree=16 with reps=1.
    """
    L = routed_wires * (2 ** log_rows)
    per_rep = extension_degree * log2(P) - log2(L)
    return reps * per_rep


def hash_collision(digest_elems=8):
    """Ideal-hash collision exponents: classical n/2, quantum BHT n/3."""
    n = digest_elems * log2(P)
    return n / 2.0, n / 3.0


def leading_term(target_q_bits, exp_bits):
    """320 * t^2 * kappa from Chiesa et al. (Theorems 6.10 and 11.3)."""
    return 320.0 * (2.0 ** (2 * target_q_bits - exp_bits))


CAT1_LAYERS = {
    "Inner block (2^18, arity 2)": dict(
        rate_bits=4, num_queries=62, pow_bits=16,
        log_domain=18 + 4, arity_bits=1, final_poly_bits=4, M=7, extension_degree=8),
    "Block wrapper (2^18, arity 4)": dict(
        rate_bits=4, num_queries=59, pow_bits=22,
        log_domain=18 + 4, arity_bits=2, final_poly_bits=5, M=7, extension_degree=8),
    "Aggregate fold (2^17, arity 4)": dict(
        rate_bits=4, num_queries=59, pow_bits=22,
        log_domain=17 + 4, arity_bits=2, final_poly_bits=5, M=7, extension_degree=8),
    "Release wrapper (2^16, arity 4)": dict(
        rate_bits=4, num_queries=59, pow_bits=22,
        log_domain=16 + 4, arity_bits=2, final_poly_bits=5, M=7, extension_degree=8),
}


DEPLOYED_LAYERS = {
    "Inner block (2^18, arity 2)": dict(
        rate_bits=4, num_queries=62, pow_bits=16,
        log_domain=18 + 4, arity_bits=1, final_poly_bits=4, M=7, extension_degree=8),
    "Block wrapper (2^19, arity 4)": dict(
        rate_bits=4, num_queries=59, pow_bits=22,
        log_domain=19 + 4, arity_bits=2, final_poly_bits=5, M=7, extension_degree=8),
    "Aggregate fold (2^17, arity 4)": dict(
        rate_bits=4, num_queries=59, pow_bits=22,
        log_domain=17 + 4, arity_bits=2, final_poly_bits=5, M=7, extension_degree=8),
    "Release wrapper (2^15, arity 4)": dict(
        rate_bits=4, num_queries=59, pow_bits=22,
        log_domain=15 + 4, arity_bits=2, final_poly_bits=5, M=7, extension_degree=8),
}


if __name__ == "__main__":
    print("=== Leading-term extraction thresholds (2s + 1 + log2 320) ===")
    for s in (64, 96, 128):
        print(f"  s={s:3d}: exponent > {2*s + 1 + log2(320):.5f}")

    print("\n=== Deployed verifier profile (D=8, 64rw, 23 base pairs, 62 inner / 59 outer queries) ===")
    for name, cfg in DEPLOYED_LAYERS.items():
        score, m, q, f = best_partial(cfg)
        print(f"  {name:<34} m={m:6d} q={q:7.3f} f={f:7.3f} min={score:7.3f} q_nom={score/2:6.3f} lead={leading_term(64, score):.4f}")
    for lr in (15, 17, 18, 19):
        e = permutation_term(lr, 23, 64)
        print(f"  Perm 64rw 23 pairs 2^{lr}: {e:.2f} cl / {e/2:.2f} q (lead={leading_term(64, e):.4f})")
    print("\n=== Cat-1 target (D=8, 64rw, 23 reps, 62 inner / 59 outer queries) ===")
    for name, cfg in CAT1_LAYERS.items():
        score, m, q, f = best_partial(cfg)
        print(f"  {name:<34} m={m:6d} q={q:7.3f} f={f:7.3f} min={score:7.3f} q_nom={score/2:6.3f} lead={leading_term(64, score):.4f}")
    for lr in (17, 18, 19):
        e = permutation_term(lr, 23, 64)
        print(f"  Perm 64rw 23 reps 2^{lr}: {e:.2f} cl / {e/2:.2f} q (lead={leading_term(64, e):.4f})")

    print("\n=== Cat-3 target (D=8, 160rw, 56/44 reps, 112 inner / 102 outer queries) ===")
    for name, q, powb, lr, ar, fpb in [
        ("Inner block (2^18, arity 2)", 112, 16, 18, 1, 4),
        ("Block wrap / fold (2^18, arity 4)", 102, 22, 18, 2, 5),
        ("Stage-2 bridge wrap (2^19, arity 4)", 102, 22, 19, 2, 5),
        ("Ceiling wrapper (2^20, arity 4)", 102, 22, 20, 2, 5),
    ]:
        score, m, qb, fb = best_partial(dict(
            rate_bits=4, num_queries=q, pow_bits=powb, log_domain=lr + 4,
            arity_bits=ar, final_poly_bits=fpb, M=7, extension_degree=8))
        print(f"  {name:<36} m={m:2d} q={qb:7.3f} f={fb:7.3f} min={score:7.3f} q_nom={score/2:6.3f} lead={leading_term(96, score):.4f}")
    for reps in (44, 56):
        for lr in (18, 19, 20):
            e = permutation_term(lr, reps, 160)
            print(f"  Perm 160rw {reps} reps 2^{lr}: {e:.2f} cl / {e/2:.2f} q")

    print("\n=== Cat-5 target (D=16, 160rw, Design-A ext perm, 131 inner / 128 outer queries) ===")
    for name, q, powb, lr, ar, fpb in [
        ("Inner block (2^18, arity 2)", 131, 16, 18, 1, 4),
        ("Block wrap / fold (2^19, arity 4)", 128, 22, 19, 2, 5),
        ("Ceiling wrapper (2^20, arity 4)", 128, 22, 20, 2, 5),
    ]:
        for m in (10, 13):
            qb, fb = folding_and_query(4, q, powb, lr + 4, ar, fpb, m, 7, 2, 16)
            score = min(qb, fb)
            print(f"  {name:<36} m={m:2d} q={qb:7.3f} f={fb:7.3f} min={score:7.3f} q_nom={score/2:6.3f} lead={leading_term(128, score):.4f}")
    for lr in (18, 19, 20):
        e = permutation_term(lr, 1, 160, extension_degree=16)
        print(f"  Design-A ext perm 160rw 2^{lr}: {e:.2f} cl / {e/2:.2f} q")

    print("\n=== Digest collision exponents ===")
    for d in (8, 12, 13, 17):
        cl, qu = hash_collision(d)
        print(f"  {d:2d} elements ({d * log2(P):6.2f} bits): {cl:6.2f} classical, {qu:6.2f} quantum (BHT)")
