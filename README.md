# Sharp Geometric-Mean Refinements, Multivariable Obstructions, and Lifting Classifications for Bourin's 2009 Subadditivity Questions

This repository accompanies the paper *"Sharp Geometric-Mean Refinements, Multivariable Obstructions, and Lifting Classifications for Bourin's 2009 Subadditivity Questions"* by Lluís Eriksson (December 2026).

## Main Results

Building on K. M. R. Audenaert's 2015 proof (*Electron. J. Linear Algebra* 30, 80-84, arXiv:1411.6234) of the $r = 1$ commuting-pairs inequality $\|\sum_{j=1}^m A_j B_j\| \le \|(\sum_{j=1}^m A_j)(\sum_{j=1}^m B_j)\|$ (Audenaert-Kittaneh Problem 2 / Bourin 2009 Question 3, two-factor case), this paper proves:

1. **Theorem 3.1 & Corollary 3.2 (Geometric-Mean Refinement Down to $r_* = 1/2$):**
   For all $n, m \ge 1$, all pairwise commuting pairs $(A_j, B_j)$ in $\mathrm{M}_n(\mathbb{C})^+$ with $S = \sum_{j=1}^m A_j$ and $T = \sum_{j=1}^m B_j$, and every $r \ge 1/2$:
   $$\Bigl(\sum_{j=1}^m A_j B_j\Bigr)^r \prec_w (S \sharp T)^{2r} \prec_w (S^{1/2} T S^{1/2})^r \prec_w |ST|^r.$$
   Both the critical exponent $r_* = 1/2$ (simultaneously refuting every link for $r \in (0, 1/2)$) and pairwise commutativity $[A_j, B_j] = 0$ are proved exact.

2. **Theorem 4.1 (Equality Characterizations for $r \ge 1$):**
   For every $r \ge 1$ and every strictly increasing unitarily invariant norm: $\|L^r\| = \|(S^{1/2} T S^{1/2})^r\| \iff A_i B_j = 0$ ($i \neq j$); for $S, T > 0$, $\|(S \sharp T)^{2r}\| = \|(S^{1/2} T S^{1/2})^r\| \iff ST = TS$ via the exact commutator trace identity $\mathrm{Tr}(S^{1/2} T S^{1/2}) - \mathrm{Tr}((S \sharp T)^2) = \frac{1}{2}\|[S, (S^{-1/2} T S^{-1/2})^{1/2}]\|_2^2$; and $\|(S^{1/2} T S^{1/2})^r\| = \||ST|^r\| \iff ST = TS$.

3. **Theorems 5.1, 5.2, 5.3 (Multivariable $k \ge 3$ Dichotomy & $2 \times 2$ Resolution):**
   - Universal Karcher and log-Euclidean weak majorization chain for all $k \ge 2, m \ge 1, n \ge 1, r \ge 1/k$ (sharp threshold $r_*(k) = 1/k$).
   - Complete refutation of the general commuting $k$-tuple generalization of Audenaert (2015) for all $k \ge 3, n \ge 2$: exact Schatten-$p$ classification at $k = 3, m = 2$ (holds iff $p = 1$), exponential blowup in $k = 3d$ for all $p \in [1, \infty]$ (certified $k = 9$ trace-norm failure $500^2 = 250000 > 226981 = 61^3$), and polynomial blowup in dimension $n = 2^r$ at fixed $k = 3$.
   - Complete resolution of Bourin's $k$-factor power inequality $\|A^p + B^q\| \le \|\prod_{i=1}^k (A^{p_i} + B^{q_i})\|$ on $\mathrm{M}_2(\mathbb{C})^+$ for all $k \ge 2$, $p_i, q_i \ge 0$, and all unitarily invariant norms, plus all-$n$ trace norm at $k = 3$ (the $n \ge 3, k \ge 3$ power case remains open).

4. **Theorems 6.1 & 6.3, Remark 6.2 (Conditional Classifications of Bourin Questions 1 and 2):**
   Complete classifications of Question 1 under both the positive-cone reading (holds iff $\|\cdot\| = c\|\cdot\|_\infty$) and full-algebra preimage reading (holds for all norms iff $k \le n$, and for $k > n$ iff $\|\cdot\| = c\|\cdot\|_\infty$), and of Question 2 across literal, expansive-lifting, and contractive-lifting readings for all $(n, k)$ and norms (including $\|\cdot\|_\infty$).

## Verification Architecture

| Layer | File(s) | Command |
|---|---|---|
| Layer 1: Zero-float exact-$\mathbb{Q}$ + 80-digit FLINT-Arb | `verify/verify_zero_float.py` | `python3 verify/verify_zero_float.py` |
| Layer 2: 80-digit `mpmath` cross-check | `verify/hp_check.py` | `python3 verify/hp_check.py` |
| Layer 3: Unit, stress & negative-control `pytest` suite (11 tests) | `verify/test_suite.py` | `PYTHONPATH=. pytest -W error -v` |
| Layer 4: Lean 4.36.0 `Init`-only algebraic/witness formalization (18 theorems) | `lean/BourinQuestions.lean`, `lean/AuditAxioms.lean` | `cd lean && lake build && lake env lean -DwarningAsError=true AuditAxioms.lean` |
| Layer 5: Manuscript | `paper/main.tex`, `paper/main.pdf` | `cd paper && pdflatex main.tex && pdflatex main.tex` |

## License

MIT License. See [LICENSE](LICENSE).
