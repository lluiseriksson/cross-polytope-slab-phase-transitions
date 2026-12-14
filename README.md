# Integral Formulas, Inflection Dichotomies, and Phase Transitions for Slabs and Non-Central Sections of the Cross-Polytope

**Author:** Lluis Eriksson  
**License:** MIT

This repository contains the manuscript and full five-layer formal and computational verification suite accompanying *"Integral Formulas, Inflection Dichotomies, and Phase Transitions for Slabs and Non-Central Sections of the Cross-Polytope"*, addressing Hermann Konig's AIM 2006 Problem 1.48 (*Fourier Analytic Methods in Convex Geometry*).

## Main Results

1. **Theorem 1 (Universal representations):** Absolutely convergent real Fourier integrals for $V_1(a,t)$ and $A_1(a,t)$, a Cauchy contour integral and multi-vertex divided-difference residue formula, and a Dirichlet-simplex master identity $V_1(a,t) = \mathbb{E}[\psi_{n,t}(\sum U_j a_j^2)]$ governed by explicit odd polynomials $P_n \in \mathbb{Q}[s]$ satisfying $P_n'(s) = n 2^{1-n} s^{n-1} P_{n-1}^{\mathrm{Leg}}(1/s)$.
2. **Theorem 2 (Exact inflection dichotomy at $n = 5$):** $\psi_{n,t}$ is strictly convex on $(t^2, \infty)$ for $n \in \{2,3,4\}$, whereas for every $n \ge 5$ it has a unique inflection point $s_*(n) \in (0,1)$ with $\sqrt{n}\,s_*(n) \to \sqrt{6}$, flipping $f_n$ from a strict local minimizer to a strict local maximizer above $t_*(n) = s_*(n)/\sqrt{n}$.
3. **Theorem 3 (One-spike cap maximal slabs and first-order transition):** Exact maximizer on $\mathcal{C}_1(t)$ across all $n \ge 2$, with bifurcation $t_{\mathrm{bif}}(n) = 2/(n+2)$, smooth merger into $f_n$ for $n \le 4$, and exact rational boundary exit $t_c(n) = 2/n < 1/\sqrt{n}$ with strict first-order phase transition $t_{\mathrm{jump}}(n) \in (2/n, 1/\sqrt{n})$ for all $n \ge 5$.
4. **Theorem 4 (Global minimal slabs and exact $n_0 = 17$ refutation):**
   - Small-width global minimality of $f_n$ on $(0, t_{\mathrm{tan}}(n)]$ with $\lim_{n\to\infty} n t_{\mathrm{tan}}(n) = c_{\mathrm{tan}} \approx 1.68376443$.
   - Large-width global minimality of $f_1$ on $[1/\sqrt{3}, 1]$ for all $n \ge 3$ (extending Liu-Tkocz from $1/\sqrt{2}$).
   - Exact $n_0 = 17$ refutation of the $\{f_1, f_n\}$ minimal-slab dichotomy: at $t_{\mathrm{cross}}(n)$, $V_1(f_2) > V_1(f_1)$ for $3 \le n \le 16$, while $V_1(f_2) < V_1(f_1)$ for every integer $n \ge 17$.
5. **Theorem 5 (Complete global classifications in $B_1^2$ and $B_1^3$):** Exact min and max for $B_1^2$ and exact global min for $B_1^3$ across all $t \in (0,1]$.
6. **Theorem 6 (Non-central hyperplane sections):** Strict instability of $f_1$ for $A_1(\cdot,t)$ on $(0, 3/(n+2))$ and certified intervals on which $A_1(f_2, t) > A_1(f_1, t)$.

## Verification Layers

- **Layer 1 (`verify/verify_zero_float.py`):** AST `(0, 0, 0)` zero-float exact rational (`fractions.Fraction`) and ball-arithmetic (`python-flint` `arb`) certification of all 8 blocks.
- **Layer 2 (`verify/hp_check.py`):** Independent 50-digit `mpmath` check (`HP_ALL_PASS`).
- **Layer 3 (`tests/test_cross_polytope_slabs.py`):** `pytest -W error` suite including adversarial negative controls and symbolic derivative checks.
- **Layer 4 (`lean/CrossPolytopeSlabs.lean`):** Pure `Init`-only Lean 4.36.0 formalization (`-DwarningAsError=true`, zero `sorry`/`admit`/`native_decide`, axioms `<= {propext, Quot.sound}`).
- **Layer 5 (`paper/main.tex`, `paper/main.pdf`):** Clean LaTeX manuscript (zero warnings, zero overfull/underfull hboxes).

## Reproducing Locally

```bash
pip install python-flint mpmath sympy pytest
python verify/verify_zero_float.py
python verify/hp_check.py
pytest -W error -v tests/
lean -DwarningAsError=true lean/CrossPolytopeSlabs.lean
```
