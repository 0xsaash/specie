# Permutation term with the Johnson list-size factor

`listperm.py` imports the target's own calculator (`targets/specie/specie/docs/security/soundness-calc.py`)
and, for each row count and challenge count, searches the multiplicity m for the best
min(FRI query term, FRI fold term, permutation term - log2 L(m)), where L(m) = (m + 1/2)/sqrt(rho)
is the Johnson list-size estimate the soundness paper itself quotes (§"Reed--Solomon proximity testing").

Run: `python3 -I listperm.py` (standard library only). Output is in `output.txt`.

This is a model of the error accounting, not the verifier code path. It shows that at 2^19 rows with
23 base-field pairs and 64 routed wires no choice of m reaches the paper's 137.32-bit criterion
(best is about 132.8 bits), while 2^18 rows, or 26-27 pairs at 2^19, do.
