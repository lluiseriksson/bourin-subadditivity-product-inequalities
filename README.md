# Complete Resolution of Bourin's 2009 Matrix Subadditivity Questions and the Audenaert-Kittaneh Problem 2

This repository accompanies the paper *"Complete Resolution of Bourin's 2009 Matrix Subadditivity Questions and the Audenaert-Kittaneh Problem 2"* by Lluís Eriksson (December 2026).

## Main Results

1. **Theorem 1 (Affirmative Resolution of Bourin 2009 Question 3 & Audenaert-Kittaneh Problem 2):**
   For all $n, m \ge 1$, all commuting positive semidefinite pairs $(A_j, B_j)$ in $\mathrm{M}_n(\mathbb{C})^+$ with $S = \sum_{j=1}^m A_j$ and $T = \sum_{j=1}^m B_j$, and every $r \ge 1/2$:
   $$\Bigl(\sum_{j=1}^m A_j B_j\Bigr)^r \prec_w (S \sharp T)^{2r} \prec_w (S^{1/2} T S^{1/2})^r \prec_w |ST|^r.$$
   Specializing $m = 2, r = 1, A_1 = A^p, B_1 = A^q, A_2 = B^p, B_2 = B^q$ resolves both Audenaert-Kittaneh Problem 2 ($\|A^{p+q}+B^{p+q}\| \le \|(A^p+B^p)(A^q+B^q)\|$) and Bourin's stronger symmetrized question. Both the critical exponent $r_* = 1/2$ and pairwise commutativity $[A_j, B_j] = 0$ are proved exact.

2. **Theorem 2 (Complete Equality Characterization):**
   For every $r \ge 1$ and every strictly increasing unitarily invariant norm (including $\|\cdot\|_1$ and all Schatten $p$-norms $1 \le p < \infty$), $\|L^r\| = \|(S^{1/2} T S^{1/2})^r\|$ holds iff $A_i B_j = 0$ for all $i \neq j$ ($AB = 0$ in Bourin's power case), and $\|(S^{1/2} T S^{1/2})^r\| = \||ST|^r\|$ holds iff $ST = TS$.

3. **Theorem 3 (Multivariable $k \ge 3$ Factors — Sharp Dichotomy):**
   - Universal Karcher and log-Euclidean weak majorization chain for all $k \ge 2, m \ge 1, n \ge 1, r \ge 1/k$ (sharp threshold $r_*(k) = 1/k$).
   - Complete refutation of the general commuting $k$-tuple product inequality for all $k \ge 3, n \ge 2$: exact Schatten-$p$ classification at $k = 3, m = 2$ (holds iff $p = 1$), exponential blowup in $k = 3d$ for all $p \in [1, \infty]$ (certified $k = 9$ trace-norm failure $500^2 = 250000 > 226981 = 61^3$), and polynomial blowup in dimension $n = 2^r$ at fixed $k = 3$.
   - Complete resolution of Bourin's $k$-factor power inequality in $\mathrm{M}_2(\mathbb{C})^+$ for all $k \ge 2$, all exponents $p_i, q_i > 0$, and all unitarily invariant norms, plus all-$n$ trace norm at $k = 3$.

4. **Theorem 4 (Complete If-and-Only-If Classification of Bourin 2009 Question 1):**
   Over $\mathrm{M}_n^+$, $\Phi^{-1}(\mathcal{F}_k) \subset \mathcal{F}_n \implies \|f(\Phi(M))\| \le \|\Phi(f(M))\|$ holds universally iff $\|\cdot\|$ is a positive scalar multiple of $\|\cdot\|_\infty$.

5. **Theorem 5 (Complete Refutation of Bourin 2009 Question 2):**
   Refuted in every dimension $n = k \ge 1$ and for every unitarily invariant norm (including $\|\cdot\|_\infty$) under both literal and intended lifting hypotheses, plus the contractive-lifting variant for $k > n \ge 1$.

## Five-Layer Verification Architecture

| Layer | File(s) | Command |
|---|---|---|
| Layer 1: Zero-float exact-$\mathbb{Q}$ + 80-digit FLINT-Arb | `verify/verify_zero_float.py` | `python3 verify/verify_zero_float.py` |
| Layer 2: 80-digit `mpmath` cross-check | `verify/hp_check.py` | `python3 verify/hp_check.py` |
| Layer 3: Adversarial `pytest` suite | `verify/test_suite.py` | `PYTHONPATH=. pytest -W error -v` |
| Layer 4: Lean 4.36.0 `Init`-only formalization (18 theorems) | `lean/BourinQuestions.lean`, `lean/AuditAxioms.lean` | `cd lean && lake build && lake env lean -DwarningAsError=true AuditAxioms.lean` |
| Layer 5: Publication manuscript | `paper/main.tex`, `paper/main.pdf` | `cd paper && pdflatex main.tex && pdflatex main.tex` |

## License

MIT License. See [LICENSE](LICENSE).
