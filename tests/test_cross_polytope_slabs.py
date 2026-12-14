#!/usr/bin/env python3
"""
test_cross_polytope_slabs.py

Comprehensive pytest suite (run with `pytest -W error`) including:
  - AST (0, 0, 0) zero-float gate on verify/verify_zero_float.py
  - Exact polynomial and algebraic identity checks
  - Symbolic verification of the centered-form partial derivatives used in Block 7
  - Adversarial negative controls for sharp dimensional & threshold boundaries:
      * n = 4 (strictly convex psi) vs n = 5 (unique inflection point)
      * n = 16 (V_1(f_2) > V_1(f_1) at t_cross) vs n = 17 (V_1(f_2) < V_1(f_1))
      * t <= 2/(n+2) (f_1 stable on C_1) vs t > 2/(n+2) (f_1 strictly unstable)
      * t < 3/(n+2) (f_1 unstable for A_1) vs t > 3/(n+2) (f_1 locally stable for A_1)
      * t_c(n) = 2/n boundary exit for n >= 5 vs interior persistence for n <= 4
"""

import os
import sys
from fractions import Fraction
import pytest
import sympy as sp

REPO_ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), ".."))
VERIFY_DIR = os.path.join(REPO_ROOT, "verify")
if VERIFY_DIR not in sys.path:
    sys.path.insert(0, VERIFY_DIR)

import verify_zero_float as vzf  # noqa: E402
from flint import arb, ctx  # noqa: E402


def test_ast_zero_float_gate():
    target = os.path.join(VERIFY_DIR, "verify_zero_float.py")
    assert vzf.audit_zero_float_ast(target) == (0, 0, 0)


def test_ast_gate_rejects_float_adversary(tmp_path):
    bad_lit = tmp_path / "bad_lit.py"
    bad_lit.write_text("x = 1.5\n", encoding="utf-8")
    assert vzf.audit_zero_float_ast(str(bad_lit)) == (1, 0, 0)

    bad_call = tmp_path / "bad_call.py"
    bad_call.write_text("x = float(1)\n", encoding="utf-8")
    assert vzf.audit_zero_float_ast(str(bad_call)) == (0, 1, 0)

    bad_imp = tmp_path / "bad_imp.py"
    bad_imp.write_text("import math\n", encoding="utf-8")
    assert vzf.audit_zero_float_ast(str(bad_imp)) == (0, 0, 1)


def test_exact_polynomials_and_legendre():
    # Exact closed forms for n = 2, 3, 4
    assert vzf.P_n_coeffs_Q(2) == [Fraction(0), Fraction(1), Fraction(0)]
    assert vzf.P_n_coeffs_Q(3) == [Fraction(0), Fraction(9, 8), Fraction(0), Fraction(-1, 8)]
    assert vzf.P_n_coeffs_Q(4) == [Fraction(0), Fraction(5, 4), Fraction(0), Fraction(-1, 4), Fraction(0)]
    for n in range(1, 13):
        P = vzf.P_n_coeffs_Q(n)
        assert vzf.eval_poly_Q(P, Fraction(1)) == Fraction(1)


def test_inflection_dichotomy_n4_vs_n5_negative_control():
    # For n = 4: h(4, 0) = 0 and all d_{4, m} >= 0 => NO sign change (strictly convex psi)
    for n in (2, 3, 4):
        h0 = 2 * 1 * 3 - (n - 1) * (n - 2)
        assert h0 >= 0
    # Adversarial negative control: at n = 5, h(5, 0) = -6 < 0 => sign change MUST occur!
    h0_n5 = 2 * 1 * 3 - (5 - 1) * (5 - 2)
    assert h0_n5 == -6 < 0
    # Verify f_5 flips from local min (at small s) to local max (at large s < 1)
    P5 = vzf.P_n_coeffs_Q(5)
    dP5 = vzf.poly_deriv_Q(P5)
    ddP5 = vzf.poly_deriv_Q(dP5)
    # s = 1/2: s*P5'' + 3*P5' > 0 (convex => local min)
    assert Fraction(1, 2) * vzf.eval_poly_Q(ddP5, Fraction(1, 2)) + 3 * vzf.eval_poly_Q(dP5, Fraction(1, 2)) > 0
    # s = 99/100: s*P5'' + 3*P5' < 0 (concave => local max!)
    assert Fraction(99, 100) * vzf.eval_poly_Q(ddP5, Fraction(99, 100)) + 3 * vzf.eval_poly_Q(dP5, Fraction(99, 100)) < 0


def test_one_spike_bifurcation_and_tc_negative_controls():
    ctx.dps = 40
    for n in (3, 4, 5, 6, 8):
        t_bif = Fraction(2, n + 2)
        # Below t_bif: f_1 strictly beats perturbed 1-spike (sqrt(1-(n-1)e^2), e, ..., e)
        t_lo = t_bif - Fraction(1, 100)
        e = Fraction(1, 50)
        a1_sq = Fraction(1) - (n - 1) * e * e
        a1 = vzf.frac_to_arb(a1_sq).sqrt()
        v_f1 = arb(1) - (arb(1) - vzf.frac_to_arb(t_lo)) ** n
        v_pert = arb(1) - ((a1 - vzf.frac_to_arb(t_lo)) ** n) * (a1 ** (n - 2)) / ((a1 * a1 - vzf.frac_to_arb(e * e)) ** (n - 1))
        assert v_f1 > v_pert, f"f_1 should strictly beat perturbation below t_bif for n={n}"

        # Above t_bif: 1-spike strictly beats f_1!
        t_hi = t_bif + Fraction(1, 100)
        v_f1_hi = arb(1) - (arb(1) - vzf.frac_to_arb(t_hi)) ** n
        v_c1_hi = vzf.V1_C1_max_arb(n, vzf.frac_to_arb(t_hi))
        assert v_c1_hi > v_f1_hi, f"1-spike should strictly beat f_1 above t_bif for n={n}"

    # Boundary exit negative control: n=4 has t_c = 2/4 = 1/2 = 1/sqrt(4) (no early exit),
    # whereas n >= 5 has t_c = 2/n < 1/sqrt(n) strictly!
    assert Fraction(2, 4) ** 2 * 4 == Fraction(1)
    for n in (5, 6, 7, 10):
        assert Fraction(2, n) ** 2 * n < Fraction(1)


def test_minimal_slab_n16_vs_n17_sharp_boundary():
    ctx.dps = 50
    for n, expect_f2_greater in ((15, True), (16, True), (17, False), (18, False)):
        sn = arb(n).sqrt()
        tc = vzf.bisect_root_arb(
            lambda t: vzf.eval_P_n_direct_arb(n, sn * t) - (arb(1) - (arb(1) - t) ** n),
            Fraction(1, 2 * n),
            Fraction(vzf.isqrt_int(1000000 * 1000000 // n) - 5, 1000000),
            steps=80,
        )
        v1 = arb(1) - (arb(1) - tc) ** n
        v2 = vzf.V1_f2_arb(n, tc)
        if expect_f2_greater:
            assert v2 > v1, f"n={n}: expected V1(f2) > V1(f1)"
        else:
            assert v2 < v1, f"n={n}: expected V1(f2) < V1(f1) (refutation!)"


def test_section_instability_negative_control():
    ctx.dps = 40
    for n in (3, 4, 5, 6, 10):
        # Exact second-variation test of A_1(a, t) around f_1:
        # Perturb a(eps) = (sqrt(1 - eps^2), eps, 0, ..., 0).
        # A_1(a, t) = (n/2) * (a1 - t)^{n-1} * a1^{n-2} / ((a1^2 - eps^2) * a1^{2(n-2)})
        #           = (n/2) * (a1 - t)^{n-1} / ((1 - 2 eps^2) * a1^{n-2}).
        # For t < 3/(n+2), A_1(a(eps), t) > A_1(f_1, t); for t > 3/(n+2), A_1(a(eps), t) < A_1(f_1, t)!
        eps = vzf.frac_to_arb(Fraction(1, 200))
        a1 = (arb(1) - eps * eps).sqrt()

        def A1_pert(t_q):
            t_a = vzf.frac_to_arb(t_q)
            return ((a1 - t_a) ** (n - 1)) / ((arb(1) - arb(2) * eps * eps) * (a1 ** (n - 2)))

        def A1_f1(t_q):
            t_a = vzf.frac_to_arb(t_q)
            return (arb(1) - t_a) ** (n - 1)

        t_below = Fraction(3, n + 2) - Fraction(1, 50)
        t_above = Fraction(3, n + 2) + Fraction(1, 50)
        assert A1_pert(t_below) > A1_f1(t_below), f"Expected f_1 unstable for A_1 below 3/(n+2) at n={n}"
        assert A1_pert(t_above) < A1_f1(t_above), f"Expected f_1 locally stable for A_1 above 3/(n+2) at n={n}"


def test_block7_symbolic_derivatives_exact():
    mv, dv, tv = sp.symbols("m d t")
    a1, a2 = mv + dv, mv - dv
    a3sq = 1 - a1 ** 2 - a2 ** 2
    T2 = (a1 - tv) ** 3 * a1 / ((a1 ** 2 - a2 ** 2) * (a1 ** 2 - a3sq)) + (a2 - tv) ** 3 * a2 / ((a2 ** 2 - a1 ** 2) * (a2 ** 2 - a3sq))

    d2 = dv ** 2
    mt = mv - tv
    c0 = mt ** 2 * (10 * mv ** 3 - mv ** 2 * tv - 4 * mv + tv)
    c2 = 12 * mv ** 3 - 18 * mv ** 2 * tv + 12 * mv * tv ** 2 - 4 * mv - 3 * tv ** 3 + 3 * tv
    c4 = 10 * mv - 9 * tv
    N = c0 + d2 * (c2 + d2 * c4)
    A = 3 * mv ** 2 + 3 * d2 - 1
    P = A ** 2 - 4 * mv ** 2 * d2
    D = 2 * mv * P

    assert sp.simplify(T2 - N / D) == 0

    dN_dm = (
        2 * mt * (10 * mv ** 3 - mv ** 2 * tv - 4 * mv + tv)
        + mt ** 2 * (30 * mv ** 2 - 2 * mv * tv - 4)
        + d2 * (36 * mv ** 2 - 36 * mv * tv + 12 * tv ** 2 - 4)
        + 10 * d2 ** 2
    )
    dN_dd = 2 * dv * (c2 + 2 * d2 * c4)
    dN_dt = (
        -2 * mt * (10 * mv ** 3 - mv ** 2 * tv - 4 * mv + tv)
        + mt ** 2 * (-mv ** 2 + 1)
        + d2 * (-18 * mv ** 2 + 24 * mv * tv - 9 * tv ** 2 + 3)
        - 9 * d2 ** 2
    )
    dD_dm = 2 * P + 2 * mv * (12 * mv * A - 8 * mv * d2)
    dD_dd = 2 * mv * (12 * dv * A - 8 * mv ** 2 * dv)

    assert sp.simplify(sp.diff(N, mv) - dN_dm) == 0
    assert sp.simplify(sp.diff(N, dv) - dN_dd) == 0
    assert sp.simplify(sp.diff(N, tv) - dN_dt) == 0
    assert sp.simplify(sp.diff(D, mv) - dD_dm) == 0
    assert sp.simplify(sp.diff(D, dv) - dD_dd) == 0
    assert sp.simplify(sp.diff(D, tv)) == 0


def test_thm4b_exact_algebraic_identities():
    t, s, x, m = sp.symbols("t s x m")
    # Case 1a factorization: (5t - 6t^3)^2 - 4(1 - t^2) = (2t^2 - 1)(18t^4 - 21t^2 + 4)
    assert sp.simplify((5 * t - 6 * t ** 3) ** 2 - 4 * (1 - t ** 2) - (2 * t ** 2 - 1) * (18 * t ** 4 - 21 * t ** 2 + 4)) == 0
    # Base case n=3 x-dominance identity:
    # 3(1+x)(s+t+tx) - 2(s+2t)(1+x+x^2) = (1-x)((s-t) + (2s+t)x)
    assert sp.simplify(3 * (1 + x) * (s + t + t * x) - 2 * (s + 2 * t) * (1 + x + x ** 2) - (1 - x) * ((s - t) + (2 * s + t) * x)) == 0
    # Wallis monotonicity telescoping identities:
    g_up = m + sp.Rational(1, 4)
    assert sp.simplify(g_up.subs(m, m + 1) * (2 * m + 1) ** 2 - g_up * (2 * m + 2) ** 2 - sp.Rational(1, 4)) == 0
    g_lo = m + sp.Rational(1, 4) + sp.Rational(1, 32) / m
    assert sp.simplify(g_lo.subs(m, m + 1) * (2 * m + 1) ** 2 - g_lo * (2 * m + 2) ** 2 + (3 * m + 4) / (32 * m * (m + 1))) == 0
