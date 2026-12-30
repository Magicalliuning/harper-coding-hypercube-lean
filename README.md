# On a Coding Problem of Harper (`arXiv:2612.33646`) — Lean 4 Formalization

Pure-Mathlib Lean 4 (`v4.35.0`) formalization of Anyuan Tian, *On a coding problem of Harper* (`arXiv:2612.33646v1`).

## Formalized Results (`Challenge.lean` / `Solution.lean`)

1. **`HarperCoding.harper_coding_main`** (Theorem 1.1): For every $n \ge 1$ and $1 < r < 2$, every numbering $f : \{0,1\}^n \simeq \{0,\dots,2^n-1\}$ satisfies $\mathcal{E}_r(\mathrm{bin}) \le \mathcal{E}_r(f)$, with equality if and only if $f$ is obtained from $\mathrm{bin}$ by permuting and complementing coordinates.
2. **`HarperCoding.harper_coding_r_eq_two`** (Section 2, $r = 2$): Optimality and full hyperoctahedral uniqueness of $\mathrm{bin}$ for $\mathcal{E}_2$ across all $n \ge 1$.
3. **`HarperCoding.energy_comparison`** (Proposition 2.1): $\mathcal{V}_t(f) \le \mathcal{H}_t(f)$ for all $f : Q_n \to \mathbb{R}$ and $t > 0$, with equality for every affine $f$, and when $t \ge \mathcal{E}_\infty(f)$, equality holds only for affine $f$.
4. **`HarperCoding.rearrangement_energy_le`** (Lemma 2.2): $\mathcal{V}_t(\mathrm{bin}) \le \mathcal{V}_t(f)$ for every numbering $f$ and $t > 0$, proved from scratch via Hart's binary popcount proof of Harper's edge-isoperimetric theorem, discrete coarea, and the rearrangement inequality.
5. **`HarperCoding.cycle_space_projection_bound`** (Lemma 3.1): For every edge function $q$, there exists $p \in q + \ker D^*$ with $\|p\|_\infty \le \|q\|_\infty$ and $2\|p\|_2^2 \le \|D^* q\|_2^2$, proved via compactness on $(q + \ker D^*) \cap K_t$, 2D-face cycle perturbations, and the exact square-face identity Eq. (3.4).
6. **`HarperCoding.binary_not_optimal_for_r_gt_two`** (Section 4 Example): For every $r > 2$, for all sufficiently large $n \ge 3$, the modified numbering $A_n$ satisfies $\mathcal{E}_r(A_n) < \mathcal{E}_r(\mathrm{bin})$.

## Modules

- `HarperCoding/Hypercube.lean`: $Q_n$ operators $D, D^*$, adjointness, square-face identity Eq. (3.4), hyperoctahedral invariance, and affine numbering classification.
- `HarperCoding/EdgeIsoperimetry.lean`: Hart's proof of Harper's edge-isoperimetric inequality, discrete coarea, rearrangement inequality, and Lemma 2.2.
- `HarperCoding/CycleDuality.lean`: Duality Eq. (3.1), Lemma 3.1, and Proposition 2.1.
- `HarperCoding/MainTheorem.lean`: Compact-interval Huber mixture formula, Theorem 1.1, $r = 2$ uniqueness, and Section 4 $r > 2$ counterexample.
