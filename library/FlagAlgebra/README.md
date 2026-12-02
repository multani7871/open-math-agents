# FlagAlgebra (work in progress)

A Lean 4 / Mathlib library toward a kernel-checked proof of Erdős Problem 23 for n = 5
(`Erdos23.erdos_23.variants.n5`) along the route of arXiv:2606.28041 (finite flag algebras +
blow-up integrality). Compiled against the Mathlib pinned by formal-conjectures 9097e2f90e66.

Done (no `sorry`; axioms: propext, Classical.choice, Quot.sound):
- `Averaging.lean`: `sum_count_powersetCard`, the subset-averaging ("chain rule") identity.
- `Blowup.lean`: `mono`, `bip2` (= 2β), `blowup`, and `bip2_blowup : bip2 (G[t]) = t^2 * bip2 G`.

Still missing for n = 5:
- induced densities of small graphs and the finite positivity (Cauchy–Schwarz) expansion;
- a verified enumeration of the 12172 order-10 states used by the certificate;
- the certificate itself (only partly published; full tables must be regenerated);
- the Balogh–Clemen–Lidický density tails.

Check a file with: `cd <formal-conjectures> && lake env lean <path>/Blowup.lean`.
