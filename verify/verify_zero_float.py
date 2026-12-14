#!/usr/bin/env python3
"""
verify_zero_float.py

Zero-float (AST 0, 0, 0) exact rational (fractions.Fraction) and rigorous
ball-arithmetic (python-flint arb) certification of all theorems and numerical
constants in:

  "Integral Formulas, Inflection Dichotomies, and Phase Transitions for
   Slabs and Non-Central Sections of the Cross-Polytope"
  Author: Lluis Eriksson

Covers 9 blocks:
  Block 0: AST (0, 0, 0) self-audit (0 float literals, 0 float() calls, 0 float imports).
  Block 1: Exact Q[s] polynomials P_n(s), P_n(1)=1, and Legendre derivative identity (n=1..20).
  Block 2: Exact Descartes sequence d_{n,m}, n<=4 convexity vs n>=5 unique inflection s_*(n) (n=2..20).
  Block 3: Exact 1-spike cubic cancellation, t_c(n)=2/n rational boundary, and first-order jump t_jump(n) (n=5..12).
  Block 4: Exact tangent-line global-min thresholds s_tan(n), t_tan(n) (n=2..20) and asymptotic c_tan.
  Block 5: Rigorous certification of Theorem 4(b) (global min = f_1 for t >= 1/sqrt(3), all n >= 3).
  Block 6: Rigorous certification of Theorem 4(c) (exact n_0 = 17 refutation for ALL n >= 2:
           exact n=2..119 + uniform interval proof over u = 1/n in [0, 1/120], plus Laplace limit c_*).
  Block 7: Rigorous centered-form certification of Theorem 5 (n=3 Region 2 minimal slab on [37/100, 1/sqrt(3)]).
  Block 8: Rigorous certification of Theorem 6 (non-central section crossings A_1(f_2, t) > A_1(f_1, t)).
"""

import ast
import json
import os
import sys
import time
from fractions import Fraction
from flint import arb, ctx

FORBIDDEN_IMPORTS = frozenset(
    {"math", "cmath", "numpy", "scipy", "mpmath", "decimal", "random", "statistics"}
)


def audit_zero_float_ast(filepath):
    """Return (float_literals, float_calls, forbidden_imports) for filepath."""
    with open(filepath, "r", encoding="utf-8") as fh:
        tree = ast.parse(fh.read(), filename=filepath)
    float_type = type(arb(1).__float__())
    float_lits = 0
    float_calls = 0
    bad_imports = 0
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float_type):
            float_lits += 1
        elif isinstance(node, ast.Call):
            fn = node.func
            if isinstance(fn, ast.Name) and fn.id == "float":
                float_calls += 1
        elif isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] in FORBIDDEN_IMPORTS:
                    bad_imports += 1
        elif isinstance(node, ast.ImportFrom):
            if node.module and node.module.split(".")[0] in FORBIDDEN_IMPORTS:
                bad_imports += 1
    return (float_lits, float_calls, bad_imports)


def frac_to_arb(q):
    return arb(q.numerator) / arb(q.denominator)


def mk_iv(lo_f, hi_f):
    mid = (lo_f + hi_f) / 2
    rad = (hi_f - lo_f) / 2
    return arb(frac_to_arb(mid), frac_to_arb(rad))


def arb_iv_dict(x, digits=12):
    return {
        "mid": x.str(digits, radius=False),
        "lower": x.lower().str(digits, radius=False),
        "upper": x.upper().str(digits, radius=False),
    }


def comb_int(n, k):
    if k < 0 or k > n:
        return 0
    if k > n - k:
        k = n - k
    num = 1
    den = 1
    for i in range(1, k + 1):
        num *= (n - k + i)
        den *= i
    return num // den


def fact_int(n):
    res = 1
    for i in range(2, n + 1):
        res *= i
    return res


def isqrt_int(n):
    if n <= 0:
        return 0
    x = n
    y = (x + 1) // 2
    while y < x:
        x = y
        y = (x + n // x) // 2
    return x


def P_n_coeffs_Q(n):
    """Exact coefficients c_k of P_n(s) = sum_{k=0}^n c_k s^k in Q[s]."""
    coeffs = [Fraction(0)] * (n + 1)
    fn_1 = fact_int(n - 1)
    for j in range((n - 1) // 2 + 1):
        prod = Fraction(1)
        for r in range(n - 1):
            prod *= Fraction(2 * n - 3 - 2 * j - 2 * r, 2)
        coeffs[2 * j + 1] = Fraction(comb_int(n, 2 * j + 1), fn_1) * prod
    return coeffs


def poly_deriv_Q(coeffs):
    return [coeffs[k] * k for k in range(1, len(coeffs))]


def eval_poly_Q(coeffs, x):
    acc = Fraction(0)
    for c in reversed(coeffs):
        acc = acc * x + c
    return acc


def eval_poly_arb(coeffs, x):
    acc = arb(0)
    for c in reversed(coeffs):
        acc = acc * x + frac_to_arb(c)
    return acc


def eval_P_n_direct_arb(n, s_arb):
    """Evaluate P_n(s) via positive Legendre integral recurrence (zero alternating cancellation)."""
    M = (n - 1) // 2
    u = arb(1) - s_arb * s_arb
    J = s_arb
    u_pow = arb(1)
    total = J
    c_ratio = arb(1)
    for m in range(1, M + 1):
        u_pow = u_pow * u
        J = (s_arb * u_pow + arb(2 * m) * J) / arb(2 * m + 1)
        c_ratio = c_ratio * arb((n - 2 * m + 1) * (n - 2 * m)) / arb(4 * m * m)
        total = total + c_ratio * J
    return (arb(n) / (arb(2) ** (n - 1))) * total


def bisect_root_arb(fn, lo_f, hi_f, steps=90):
    """Rigorous bisection certifying a unique root in [lo, hi] via strict sign change."""
    f_lo = fn(frac_to_arb(lo_f))
    f_hi = fn(frac_to_arb(hi_f))
    assert (f_lo > 0 and f_hi < 0) or (f_lo < 0 and f_hi > 0), "Root not bracketed"
    sgn_lo = 1 if f_lo > 0 else -1
    a, b = lo_f, hi_f
    for _ in range(steps):
        m = (a + b) / 2
        fm = fn(frac_to_arb(m))
        if (sgn_lo > 0 and fm > 0) or (sgn_lo < 0 and fm < 0):
            a = m
        elif (sgn_lo > 0 and fm < 0) or (sgn_lo < 0 and fm > 0):
            b = m
        else:
            break
    fa = fn(frac_to_arb(a))
    fb = fn(frac_to_arb(b))
    assert (fa > 0 and fb < 0) or (fa < 0 and fb > 0), "Final bracket not strict"
    return mk_iv(a, b)


def run_block1():
    poly_table = {}
    for n in range(1, 21):
        P = P_n_coeffs_Q(n)
        assert eval_poly_Q(P, Fraction(1)) == Fraction(1), f"P_{n}(1) != 1"
        assert eval_poly_Q(P, Fraction(0)) == Fraction(0), f"P_{n}(0) != 0"
        dP = poly_deriv_Q(P)
        leg_s = [Fraction(0)] * len(dP)
        scale = Fraction(n, 2 ** (n - 1))
        for m in range((n - 1) // 2 + 1):
            cm = scale * Fraction(comb_int(n - 1, 2 * m) * comb_int(2 * m, m), 4 ** m)
            for r in range(m + 1):
                leg_s[2 * r] += cm * Fraction(comb_int(m, r) * ((-1) ** r))
        assert dP == leg_s, f"Legendre identity mismatch at n={n}"
        s_test = frac_to_arb(Fraction(1, 3))
        v_poly = eval_poly_arb(P, s_test)
        v_rec = eval_P_n_direct_arb(n, s_test)
        assert abs(v_poly - v_rec) < arb(1) / (arb(10) ** 30), f"Recurrence mismatch at n={n}"
        if n <= 8:
            poly_table[str(n)] = [f"{c.numerator}/{c.denominator}" for c in P]
    return {"checked_n_range": [1, 20], "sample_polys": poly_table}


def run_block2():
    inflections = {}
    for n in range(2, 21):
        P = P_n_coeffs_Q(n)
        dP = poly_deriv_Q(P)
        ddP = poly_deriv_Q(dP)
        M = (n - 1) // 2
        c_u = [
            Fraction(n, 2 ** (n - 1))
            * Fraction(comb_int(n - 1, 2 * m) * comb_int(2 * m, m), 4 ** m)
            for m in range(M + 1)
        ]
        d_u = []
        for m in range(M + 1):
            c_next = c_u[m + 1] if m + 1 <= M else Fraction(0)
            dm = (3 + 2 * m) * c_u[m] - 2 * (m + 1) * c_next
            h_nm = 2 * (m + 1) * (2 * m + 3) - (n - 1 - 2 * m) * (n - 2 - 2 * m)
            assert dm == c_u[m] * Fraction(h_nm, 2 * (m + 1))
            d_u.append(dm)
        for num in range(1, 7):
            s_q = Fraction(num, 7)
            lhs = s_q * eval_poly_Q(ddP, s_q) + 3 * eval_poly_Q(dP, s_q)
            rhs = eval_poly_Q(d_u, 1 - s_q * s_q)
            assert lhs == rhs
        if n <= 4:
            assert all(dm >= 0 for dm in d_u) and d_u[-1] > 0
        else:
            assert d_u[0] < 0 and d_u[-1] > 0
            seen_pos = False
            for dm in d_u:
                if dm > 0:
                    seen_pos = True
                elif dm < 0:
                    assert not seen_pos
            u_star = bisect_root_arb(lambda u: eval_poly_arb(d_u, u), Fraction(0), Fraction(1))
            s_star = (arb(1) - u_star).sqrt()
            t_star = s_star / arb(n).sqrt()
            scaled = arb(n).sqrt() * s_star
            inflections[str(n)] = {
                "s_star": arb_iv_dict(s_star, 12),
                "t_star": arb_iv_dict(t_star, 12),
                "sqrt_n_s_star": arb_iv_dict(scaled, 12),
            }
    return {"convex_dims": [2, 3, 4], "inflections": inflections}


def V1_C1_max_arb(n, t):
    t_bif = arb(2) / arb(n + 2)
    t_c = arb(2) / arb(n)
    if t.upper() <= t_bif.lower():
        return arb(1) - (arb(1) - t) ** n
    if n <= 4 or t.upper() <= t_c.lower():
        disc = (arb(n - 1) ** 2 - arb(n * n * (n - 2)) * t * t).sqrt()
        a1 = (arb(n - 1) + disc) / (arb(n * n) * t)
        denom = (arb(n) * a1 * a1 - arb(1)) / arb(n - 1)
        tail = ((a1 - t) ** n) * (a1 ** (n - 2)) / (denom ** (n - 1))
        return arb(1) - tail
    a1 = (arb(1) - arb(n - 1) * t * t).sqrt()
    denom = arb(1) - arb(n) * t * t
    tail = ((a1 - t) ** n) * (a1 ** (n - 2)) / (denom ** (n - 1))
    return arb(1) - tail


def run_block3():
    rational_tc = {}
    for n in range(5, 21):
        t = Fraction(2, n)
        a1 = Fraction(n - 2, n)
        b = Fraction(2, n)
        assert a1 * a1 + (n - 1) * b * b == Fraction(1)
        assert n * n * t * a1 * a1 - 2 * (n - 1) * a1 + (n - 2) * t == Fraction(0)
        tail = ((a1 - t) ** n) * (a1 ** (n - 2)) / ((a1 * a1 - b * b) ** (n - 1))
        expected_tail = Fraction((n - 4) * ((n - 2) ** (n - 2)), n ** (n - 1))
        assert tail == expected_tail
        if n <= 10:
            vol = Fraction(1) - expected_tail
            rational_tc[str(n)] = {
                "t_c": f"{t.numerator}/{t.denominator}",
                "tail_exact": f"{expected_tail.numerator}/{expected_tail.denominator}",
                "vol_exact": f"{vol.numerator}/{vol.denominator}",
            }

    # Certify V_1(f_n, 2/n) < V_1(a^*(n, 2/n), 2/n) for ALL n >= 5 (proving t_jump(n) > 2/n for all n >= 5!)
    for n in range(5, 120):
        v_fn = eval_P_n_direct_arb(n, arb(2) / arb(n).sqrt())
        v_cap = arb(1) - arb(n - 4) * (arb(n - 2) ** (n - 2)) / (arb(n) ** (n - 1))
        assert v_cap > v_fn, f"Expected V1(a^*, 2/n) > V1(f_n, 2/n) at n={n}"

    # Uniform tail for ALL n >= 120 (u = 1/n in [0, 1/120]) at c = 2:
    min_tc_gap = arb(1)
    for idx in range(20):
        u_iv = mk_iv(Fraction(idx, 120 * 20), Fraction(idx + 1, 120 * 20))
        _, p_hi = P_n_bounds_u(arb(2), u_iv)
        tail_cap = (arb(1) - arb(4) * u_iv) * ((arb(1) - arb(2) * u_iv) * log1m_div_u(arb(2), u_iv)).exp()
        gap_tc = (arb(1) - tail_cap) - p_hi
        assert gap_tc > 0, f"Uniform V1(a^*,2/n) > V1(f_n,2/n) failed at idx={idx}"
        if gap_tc.lower() < min_tc_gap.lower():
            min_tc_gap = gap_tc

    jumps = {}
    for n in range(5, 13):
        P = P_n_coeffs_Q(n)
        sn = arb(n).sqrt()

        def diff_fn(t_arb):
            return eval_poly_arb(P, sn * t_arb) - V1_C1_max_arb(n, t_arb)

        lo_f = Fraction(2, n)
        hi_iv = arb(1) / sn
        hi_num = isqrt_int(1000000 * 1000000 // n) - 10
        hi_f = Fraction(hi_num, 1000000)
        assert hi_f * hi_f * n < 1
        assert diff_fn(frac_to_arb(lo_f)) < 0
        assert diff_fn(frac_to_arb(hi_f)) > 0
        t_jump = bisect_root_arb(diff_fn, lo_f, hi_f, steps=80)
        v_jump = eval_poly_arb(P, sn * t_jump)
        assert t_jump > frac_to_arb(lo_f)
        assert t_jump < hi_iv
        jumps[str(n)] = {
            "t_c": arb_iv_dict(frac_to_arb(lo_f), 10),
            "t_jump": arb_iv_dict(t_jump, 12),
            "inv_sqrt_n": arb_iv_dict(hi_iv, 12),
            "vol_at_jump": arb_iv_dict(v_jump, 12),
        }
    return {
        "rational_tc": rational_tc,
        "all_n_ge_5_tc_gap_min_n_ge_120": min_tc_gap.lower().str(8, radius=False),
        "first_order_jumps": jumps,
    }


def run_block4():
    thresholds = {}
    for n in range(2, 21):
        P = P_n_coeffs_Q(n)
        dP = poly_deriv_Q(P)

        def G_minus_1(s_arb):
            return eval_poly_arb(P, s_arb) + (s_arb / arb(2)) * eval_poly_arb(dP, s_arb) - arb(1)

        s_tan = bisect_root_arb(G_minus_1, Fraction(0), Fraction(1), steps=90)
        t_tan = s_tan / arb(n).sqrt()
        n_t_tan = arb(n) * t_tan
        if n >= 5:
            ddP = poly_deriv_Q(dP)
            gp = s_tan * eval_poly_arb(ddP, s_tan) + arb(3) * eval_poly_arb(dP, s_tan)
            assert gp > 0
        if n == 3:
            assert t_tan > frac_to_arb(Fraction(37, 100))
        thresholds[str(n)] = {
            "s_tan": arb_iv_dict(s_tan, 12),
            "t_tan": arb_iv_dict(t_tan, 12),
            "n_t_tan": arb_iv_dict(n_t_tan, 12),
        }

    sqrt_pi = arb.pi().sqrt()

    def asym_tan(c_arb):
        return (c_arb / arb(2)).erf() + (c_arb / (arb(2) * sqrt_pi)) * (-(c_arb * c_arb) / arb(4)).exp() - arb(1)

    c_tan = bisect_root_arb(asym_tan, Fraction(16, 10), Fraction(18, 10), steps=90)
    return {"thresholds": thresholds, "c_tan": arb_iv_dict(c_tan, 14)}


def run_block5():
    lo_all = Fraction(57735, 100000)
    hi_all = Fraction(70711, 100000)
    assert lo_all * lo_all * 3 < 1
    assert hi_all * hi_all * 2 > 1

    M = 200
    max_R = arb(0)
    max_B3 = arb(0)
    s2 = arb(2).sqrt()

    for k in range(M):
        tl = lo_all + (hi_all - lo_all) * k / M
        th = lo_all + (hi_all - lo_all) * (k + 1) / M
        t_iv = mk_iv(tl, th)
        s_iv = (arb(1) - t_iv * t_iv).sqrt()
        R_iv = s_iv / (arb(2) * (arb(1) - t_iv) * (s_iv + t_iv))
        assert R_iv < arb(1)
        if R_iv.upper() > max_R.upper():
            max_R = R_iv
        assert (arb(2) * t_iv - s_iv) > 0
        num3 = arb(1) - s2 * t_iv
        num3_ub = arb(num3.upper()) if num3.upper() > 0 else arb(0)
        B3_iv = (arb(3) / arb(4)) * (s_iv / (s_iv + arb(2) * t_iv)) * (num3_ub / ((arb(1) - t_iv) ** 3))
        assert B3_iv < arb(1)
        if B3_iv.upper() > max_B3.upper():
            max_B3 = B3_iv
        t2 = t_iv * t_iv
        assert (arb(18) * t2 * t2 - arb(21) * t2 + arb(4)) < 0
        assert (arb(5) - arb(6) * t2) > 0

    return {
        "t_range": [str(lo_all), str(hi_all)],
        "max_induction_ratio_R": arb_iv_dict(max_R, 12),
        "max_base_case_n3": arb_iv_dict(max_B3, 12),
    }


def V1_f2_arb(n, t):
    u = arb(2).sqrt() * t
    return arb(1) - ((arb(1) - u) ** (n - 1)) * (arb(1) + arb(n - 2) * u / arb(2))


def log1m_div_u(c_arb, u_arb):
    """Rigorous enclosure of (1/u)*log(1 - c*u) for 0 <= c*u < 1/2."""
    x = c_arb * u_arb
    assert x.upper() < arb(1) / arb(2)
    x_hi = arb(x.upper())
    rem_hi = ((c_arb ** 5) * (u_arb ** 4) / (arb(5) * (arb(1) - x_hi))).upper()
    rem_iv = arb(rem_hi / arb(2), rem_hi / arb(2))
    return -(
        c_arb
        + (c_arb ** 2) * u_arb / arb(2)
        + (c_arb ** 3) * (u_arb ** 2) / arb(3)
        + (c_arb ** 4) * (u_arb ** 3) / arb(4)
        + rem_iv
    )


def V1_f1_u(c_arb, u_arb):
    return arb(1) - log1m_div_u(c_arb, u_arb).exp()


def log_ratio_f2_f1(c_arb, u_arb):
    """Rigorous enclosure of log((1 - V_1(f_2, c*u)) / (1 - V_1(f_1, c*u)))."""
    s2 = arb(2).sqrt()
    x1 = c_arb * u_arb
    x2 = s2 * x1
    assert x2.upper() < arb(1) / arb(2)
    r1_hi = ((c_arb ** 5) * (u_arb ** 4) / (arb(5) * (arb(1) - arb(x1.upper())))).upper()
    r2_hi = (((s2 * c_arb) ** 5) * (u_arb ** 4) / (arb(5) * (arb(1) - arb(x2.upper())))).upper()
    rem1 = arb(r1_hi / arb(2), r1_hi / arb(2))
    rem2 = arb(r2_hi / arb(2), r2_hi / arb(2))
    fac = arb(1) + (c_arb / s2) * (arb(1) - arb(2) * u_arb)
    poly = (
        (arb(1) - s2) * c_arb
        + (s2 * c_arb - (c_arb ** 2) / arb(2)) * u_arb
        + (c_arb ** 2 + (arb(1) - arb(2) * s2) / arb(3) * (c_arb ** 3)) * (u_arb ** 2)
        + (arb(2) * s2 / arb(3) * (c_arb ** 3) - arb(3) / arb(4) * (c_arb ** 4)) * (u_arb ** 3)
        + (c_arb ** 4) * (u_arb ** 4)
        - (arb(1) - u_arb) * rem2
        + rem1
    )
    return fac.log() + poly


def gaussian_moments(c_arb):
    """Exact I_{2k}(c) = int_0^c y^{2k} exp(-y^2 / 4) dy for k = 0..6."""
    sp = arb.pi().sqrt()
    ec = (-(c_arb ** 2) / arb(4)).exp()
    I0 = sp * (c_arb / arb(2)).erf()
    I2 = arb(2) * I0 - arb(2) * c_arb * ec
    I4 = arb(6) * I2 - arb(2) * (c_arb ** 3) * ec
    I6 = arb(10) * I4 - arb(2) * (c_arb ** 5) * ec
    I8 = arb(14) * I6 - arb(2) * (c_arb ** 7) * ec
    I10 = arb(18) * I8 - arb(2) * (c_arb ** 9) * ec
    I12 = arb(22) * I10 - arb(2) * (c_arb ** 11) * ec
    return [I0, I2, I4, I6, I8, I10, I12]


def P_n_bounds_u(c_arb, u_arb):
    """Rigorous lower/upper bounds on P_n(c / sqrt(n)) valid for ALL u = 1/n in [0, 1/120], c in [0, 2.4]."""
    assert (c_arb * c_arb * u_arb).upper() <= arb(1) / arb(20)
    Is = gaussian_moments(c_arb)
    I0, I2, I4, I6, I8 = Is[:5]
    sp = arb.pi().sqrt()
    W_lo = arb(1) + arb(3) * u_arb / arb(8)
    W_hi = arb(1) + arb(3) * u_arb / arb(8) + u_arb ** 2
    b1_hi = (arb(1) - u_arb) / (arb(2) - arb(3) * u_arb)
    int_lo = (
        I0
        + (arb(3) * I2 / arb(8) - arb(3) * I4 / arb(32)) * u_arb
        + (I4 / arb(32) - (arb(3) / arb(256) + arb(1) / arb(12)) * I6) * (u_arb ** 2)
        - (I8 / arb(96)) * (u_arb ** 3)
    )
    lb = (W_lo / sp) * int_lo
    k1 = b1_hi * arb(26) / arb(100)
    k2 = arb(1) / arb(10)
    pe = [
        arb(1),
        u_arb / arb(4),
        -arb(3) * u_arb / arb(32) + arb(5) * (u_arb ** 2) / arb(32),
        -arb(3) * (u_arb ** 2) / arb(64) + arb(3) * (u_arb ** 3) / arb(64),
        arb(9) * (u_arb ** 2) / arb(1024) + arb(9) * (u_arb ** 4) / arb(1024),
    ]
    pb = [arb(1), k1 * u_arb, k2 * (u_arb ** 2)]
    int_hi = arb(0)
    for i, ci in enumerate(pe):
        for j, cj in enumerate(pb):
            int_hi += ci * cj * Is[i + j]
    ub = (W_hi / sp) * int_hi
    return lb, ub


def run_block6():
    old_dps = ctx.dps
    ctx.dps = 60

    exact_crossings = {}
    for n in range(2, 120):
        sn = arb(n).sqrt()

        def cross_diff(t_arb):
            return eval_P_n_direct_arb(n, sn * t_arb) - (arb(1) - (arb(1) - t_arb) ** n)

        lo_f = Fraction(1, 2 * n)
        hi_num = isqrt_int(1000000 * 1000000 // n) - 5
        hi_f = Fraction(hi_num, 1000000)
        assert hi_f * hi_f * n < 1
        assert cross_diff(frac_to_arb(lo_f)) < 0
        assert cross_diff(frac_to_arb(hi_f)) > 0
        t_cross = bisect_root_arb(cross_diff, lo_f, hi_f, steps=80)
        v1 = arb(1) - (arb(1) - t_cross) ** n
        v2 = V1_f2_arb(n, t_cross)
        gap = v2 - v1
        if n == 2:
            assert abs(t_cross - (arb(2) - arb(2).sqrt())) < arb(1) / (arb(10) ** 20)
        elif n <= 16:
            assert gap > 0, f"Expected V1(f2) > V1(f1) at n={n}, got {gap}"
        else:
            assert gap < 0, f"Expected V1(f2) < V1(f1) at n={n}, got {gap}"
        if n in (2, 3, 4, 5, 10, 15, 16, 17, 18, 20, 50, 100, 119):
            exact_crossings[str(n)] = {
                "t_cross": arb_iv_dict(t_cross, 12),
                "n_t_cross": arb_iv_dict(arb(n) * t_cross, 12),
                "v1_at_cross": arb_iv_dict(v1, 12),
                "v2_minus_v1": arb_iv_dict(gap, 10),
            }

    N0 = 120
    K_u = 250
    K_c = 16
    min_m1 = arb(1)
    min_m2 = arb(1)
    min_m3 = arb(1)
    for idx in range(K_u):
        u_lo_f = Fraction(idx, N0 * K_u)
        u_hi_f = Fraction(idx + 1, N0 * K_u)
        u_mid_f = (u_lo_f + u_hi_f) / 2
        u_iv = mk_iv(u_lo_f, u_hi_f)
        u_mid = frac_to_arb(u_mid_f)
        c_lo = arb(23755) / arb(10000) - (arb(53) / arb(10)) * u_mid
        c_hi = arb(23775) / arb(10000) - (arb(42) / arb(10)) * u_mid
        d1 = V1_f1_u(c_lo, u_iv) - P_n_bounds_u(c_lo, u_iv)[1]
        d2 = P_n_bounds_u(c_hi, u_iv)[0] - V1_f1_u(c_hi, u_iv)
        assert d1 > 0, f"Uniform d1 failed at idx={idx}"
        assert d2 > 0, f"Uniform d2 failed at idx={idx}"
        if d1.lower() < min_m1.lower():
            min_m1 = d1
        if d2.lower() < min_m2.lower():
            min_m2 = d2
        for jc in range(K_c):
            a_c = c_lo + (c_hi - c_lo) * arb(jc) / arb(K_c)
            b_c = c_lo + (c_hi - c_lo) * arb(jc + 1) / arb(K_c)
            c_sub = arb((a_c + b_c) / arb(2), (b_c - a_c) / arb(2))
            d3 = log_ratio_f2_f1(c_sub, u_iv)
            assert d3 > 0, f"Uniform d3 failed at idx={idx}, jc={jc}"
            if d3.lower() < min_m3.lower():
                min_m3 = d3

    def laplace_fn(c_arb):
        return (c_arb / arb(2)).erf() - (arb(1) - (-c_arb).exp())

    c_star = bisect_root_arb(laplace_fn, Fraction(23, 10), Fraction(25, 10), steps=90)
    s2 = arb(2).sqrt()
    lim_log_ratio = (arb(1) + c_star / s2).log() + (arb(1) - s2) * c_star
    assert lim_log_ratio > 0

    ctx.dps = old_dps
    return {
        "exact_crossings": exact_crossings,
        "uniform_tail": {
            "N0": N0,
            "K_u": K_u,
            "K_c": K_c,
            "min_m1": arb_iv_dict(min_m1, 8),
            "min_m2": arb_iv_dict(min_m2, 8),
            "min_m3": arb_iv_dict(min_m3, 8),
        },
        "c_star": arb_iv_dict(c_star, 14),
        "limit_log_ratio": arb_iv_dict(lim_log_ratio, 12),
    }


def target_lb_n3(th_f):
    tu = frac_to_arb(th_f)
    f1 = (arb(1) - tu) ** 3
    s3 = arb(3).sqrt()
    f3 = arb(1) - (arb(3) * s3 / arb(8)) * tu * (arb(3) - tu ** 2)
    return f1.lower() if f1.lower() >= f3.lower() else f3.lower()


def T2_plus_md_ub(m, d, t):
    d2 = d * d
    den = arb(2) * m * ((m + t) * (m + t) - d2)
    if den.lower() <= 0:
        return None
    num = (m - t) * (arb(2) * m * m + arb(3) * m * t - t * t) + d2 * (arb(3) * t - arb(2) * m)
    return (num / den).upper()


def T2_drop2_md_ub(m, d, t):
    if d.lower() <= 0:
        return None
    den2 = arb(3) * m * m + arb(2) * m * d + arb(3) * d * d - arb(1)
    if den2.lower() <= 0:
        return None
    a1 = m + d
    return (((a1 - t) ** 3) * a1 / (arb(4) * m * d * den2)).upper()


def T2_md_direct_ub(m, d, t):
    d2 = d * d
    den1 = arb(3) * d2 - arb(2) * d * m + arb(3) * m * m - arb(1)
    den2 = arb(3) * d2 + arb(2) * d * m + arb(3) * m * m - arb(1)
    if den1.lower() <= 0 or den2.lower() <= 0:
        return None
    mt = m - t
    c0 = mt * mt * (arb(10) * (m ** 3) - m * m * t - arb(4) * m + t)
    c2 = arb(12) * (m ** 3) - arb(18) * m * m * t + arb(12) * m * t * t - arb(4) * m - arb(3) * (t ** 3) + arb(3) * t
    c4 = arb(10) * m - arb(9) * t
    return ((c0 + d2 * (c2 + d2 * c4)) / (arb(2) * m * den1 * den2)).upper()


def T2_md_centered_ub(m, d, t):
    d2 = d * d
    den1 = arb(3) * d2 - arb(2) * d * m + arb(3) * m * m - arb(1)
    den2 = arb(3) * d2 + arb(2) * d * m + arb(3) * m * m - arb(1)
    if den1.lower() <= 0 or den2.lower() <= 0:
        return None
    mm, md, mt_ = arb(m.mid()), arb(d.mid()), arb(t.mid())
    md2 = md * md
    D_m = (
        arb(2)
        * mm
        * (arb(3) * md2 - arb(2) * md * mm + arb(3) * mm * mm - arb(1))
        * (arb(3) * md2 + arb(2) * md * mm + arb(3) * mm * mm - arb(1))
    )
    mmt = mm - mt_
    N_m = (
        mmt * mmt * (arb(10) * (mm ** 3) - mm * mm * mt_ - arb(4) * mm + mt_)
        + md2 * (arb(12) * (mm ** 3) - arb(18) * mm * mm * mt_ + arb(12) * mm * mt_ * mt_ - arb(4) * mm - arb(3) * (mt_ ** 3) + arb(3) * mt_)
        + md2 * md2 * (arb(10) * mm - arb(9) * mt_)
    )
    fm = N_m / D_m
    mt = m - t
    c0 = mt * mt * (arb(10) * (m ** 3) - m * m * t - arb(4) * m + t)
    c2 = arb(12) * (m ** 3) - arb(18) * m * m * t + arb(12) * m * t * t - arb(4) * m - arb(3) * (t ** 3) + arb(3) * t
    c4 = arb(10) * m - arb(9) * t
    N = c0 + d2 * (c2 + d2 * c4)
    D = arb(2) * m * den1 * den2
    f_iv = N / D
    dN_dm = (
        arb(2) * mt * (arb(10) * (m ** 3) - m * m * t - arb(4) * m + t)
        + mt * mt * (arb(30) * m * m - arb(2) * m * t - arb(4))
        + d2 * (arb(36) * m * m - arb(36) * m * t + arb(12) * t * t - arb(4))
        + arb(10) * d2 * d2
    )
    dN_dd = arb(2) * d * (c2 + arb(2) * d2 * c4)
    dN_dt = (
        -arb(2) * mt * (arb(10) * (m ** 3) - m * m * t - arb(4) * m + t)
        + mt * mt * (-m * m + arb(1))
        + d2 * (-arb(18) * m * m + arb(24) * m * t - arb(9) * t * t + arb(3))
        - arb(9) * d2 * d2
    )
    A = arb(3) * m * m + arb(3) * d2 - arb(1)
    P = A * A - arb(4) * m * m * d2
    dD_dm = arb(2) * P + arb(2) * m * (arb(12) * m * A - arb(8) * m * d2)
    dD_dd = arb(2) * m * (arb(12) * d * A - arb(8) * m * m * d)
    df_dm = (dN_dm - f_iv * dD_dm) / D
    df_dd = (dN_dd - f_iv * dD_dd) / D
    df_dt = dN_dt / D
    err = abs(df_dm) * arb(m.rad()) + abs(df_dd) * arb(d.rad()) + abs(df_dt) * arb(t.rad())
    return (fm + err).upper()


def run_block7():
    old_dps = ctx.dps
    ctx.dps = 20
    assert Fraction(5774, 10000) ** 2 * 3 > 1
    assert Fraction(71, 100) ** 2 * 2 > 1
    assert Fraction(93, 100) ** 2 + Fraction(37, 100) ** 2 > 1
    stack = [
        (
            Fraction(37, 100),
            Fraction(5774, 10000),
            Fraction(37, 100),
            Fraction(71, 100),
            Fraction(0, 1),
            Fraction(30, 100),
        )
    ]
    checked = 0
    pruned = 0
    min_margin = arb(1)
    while stack:
        tl, th, ml, mh, dl, dh = stack.pop()
        if 3 * tl * tl > 1 or mh - dl < tl or 2 * (ml * ml + dl * dl) > 1 or 2 * (mh * mh + dh * dh) < 1 - th * th:
            pruned += 1
            continue
        t_iv = mk_iv(tl, th)
        m_iv = mk_iv(ml, mh)
        d_iv = mk_iv(dl, dh)
        tgt = target_lb_n3(th)
        ok = False
        for fn in (T2_plus_md_ub, T2_drop2_md_ub, T2_md_direct_ub, T2_md_centered_ub):
            ub = fn(m_iv, d_iv, t_iv)
            if ub is not None and ub < tgt:
                mg = arb(tgt) - arb(ub)
                if mg.lower() < min_margin.lower():
                    min_margin = mg
                ok = True
                break
        if ok:
            checked += 1
            continue
        wt, wm, wd = th - tl, mh - ml, dh - dl
        assert max(wt, wm, wd) > Fraction(1, 50000)
        if wt >= wm and wt >= wd:
            mid = (tl + th) / 2
            stack.append((tl, mid, ml, mh, dl, dh))
            stack.append((mid, th, ml, mh, dl, dh))
        elif wm >= wd:
            mid = (ml + mh) / 2
            stack.append((tl, th, ml, mid, dl, dh))
            stack.append((tl, th, mid, mh, dl, dh))
        else:
            mid = (dl + dh) / 2
            stack.append((tl, th, ml, mh, dl, mid))
            stack.append((tl, th, ml, mh, mid, dh))
    ctx.dps = old_dps
    return {
        "t_range": ["37/100", "5774/10000"],
        "boxes_certified": checked,
        "boxes_pruned": pruned,
        "min_margin_lower": min_margin.lower().str(8, radius=False),
    }


def run_block8():
    s2 = arb(2).sqrt()
    # Part A: Uniform proof that A_1(f_2, 3/(n+2)) > A_1(f_1, 3/(n+2)) for EVERY integer n >= 3!
    # Exact check for n = 3..24:
    for n in range(3, 25):
        t = arb(3) / arb(n + 2)
        u2 = s2 * t
        diff = (arb(1) / s2) * ((arb(1) - u2) ** (n - 2)) * (arb(1) + arb(n - 2) * u2) - ((arb(1) - t) ** (n - 1))
        assert diff > 0, f"Expected A1(f2) > A1(f1) at t=3/(n+2) for n={n}"
    # Uniform check over u = 1/(n+2) in [0, 1/27] (all n >= 25):
    min_sec_lr = arb(10)
    for idx in range(20):
        u_iv = mk_iv(Fraction(idx, 27 * 20), Fraction(idx + 1, 27 * 20))
        lr = (
            (arb(1) - arb(4) * u_iv) * log1m_div_u(arb(3) * s2, u_iv)
            - (arb(1) - arb(3) * u_iv) * log1m_div_u(arb(3), u_iv)
            + ((arb(1) + arb(3) * s2 * (arb(1) - arb(4) * u_iv)) / s2).log()
        )
        assert lr > 0, f"Uniform A1(f2) > A1(f1) failed at idx={idx}"
        if lr.lower() < min_sec_lr.lower():
            min_sec_lr = lr

    # Part B: Certified crossing intervals (t_lo^sec(n), t_hi^sec(n)) for representative dimensions
    crossings = {}
    for n in (3, 4, 5, 6, 8, 10, 20, 50):
        def sec_diff(t_arb):
            u = s2 * t_arb
            return (arb(1) / s2) * ((arb(1) - u) ** (n - 2)) * (arb(1) + arb(n - 2) * u) - ((arb(1) - t_arb) ** (n - 1))

        t_mid = Fraction(3, n + 2) if n >= 5 else Fraction(4, 10)
        assert sec_diff(frac_to_arb(t_mid)) > 0, f"Expected A1(f2) > A1(f1) at t_mid for n={n}"
        assert sec_diff(arb(0)) < 0
        t_lo = bisect_root_arb(sec_diff, Fraction(0), t_mid, steps=80)
        hi_f = Fraction(7071, 10000)
        assert hi_f * hi_f * 2 < 1
        assert sec_diff(frac_to_arb(hi_f)) < 0
        t_hi = bisect_root_arb(sec_diff, t_mid, hi_f, steps=80)
        assert t_hi > frac_to_arb(Fraction(3, n + 2))
        crossings[str(n)] = {
            "t_lo_sec": arb_iv_dict(t_lo, 12),
            "t_hi_sec": arb_iv_dict(t_hi, 12),
            "f1_instab_3_over_np2": arb_iv_dict(frac_to_arb(Fraction(3, n + 2)), 10),
        }
    return {
        "all_n_ge_3_certified": True,
        "min_log_ratio_n_ge_25": min_sec_lr.lower().str(8, radius=False),
        "section_crossings": crossings,
    }


def main():
    t_start = time.time()
    ctx.dps = 40
    ast_counts = audit_zero_float_ast(os.path.abspath(__file__))
    assert ast_counts == (0, 0, 0), f"AST zero-float gate FAILED: {ast_counts}"
    print(f"[Block 0] AST zero-float self-audit PASSED: {ast_counts}")

    b1 = run_block1()
    print("[Block 1] Exact Q[s] P_n(s) & Legendre identity PASSED (n=1..20)")
    b2 = run_block2()
    print("[Block 2] Descartes dichotomy & inflections s_*(n) PASSED (n=2..20)")
    b3 = run_block3()
    print("[Block 3] 1-spike max slab, t_c=2/n, first-order jumps t_jump(n) PASSED (n=5..12)")
    b4 = run_block4()
    print("[Block 4] Tangent-line global min thresholds & c_tan PASSED (n=2..20)")
    b5 = run_block5()
    print("[Block 5] Theorem 4(b) global min = f_1 for t >= 1/sqrt(3) PASSED (all n >= 3)")
    b6 = run_block6()
    print("[Block 6] Theorem 4(c) exact n_0 = 17 refutation PASSED (ALL n >= 2!)")
    b7 = run_block7()
    print(f"[Block 7] Theorem 5 n=3 Region 2 minimal slab PASSED (boxes={b7['boxes_certified']})")
    b8 = run_block8()
    print("[Block 8] Theorem 6 non-central section crossings PASSED")

    out = {
        "ast_audit": list(ast_counts),
        "block1": b1,
        "block2": b2,
        "block3": b3,
        "block4": b4,
        "block5": b5,
        "block6": b6,
        "block7": b7,
        "block8": b8,
    }
    if "--out-json" in sys.argv:
        idx = sys.argv.index("--out-json")
        out_path = sys.argv[idx + 1]
        with open(out_path, "w", encoding="utf-8") as fh:
            json.dump(out, fh, indent=2)
        print(f"Wrote certified constants JSON to {out_path}")

    elapsed = int(time.time() - t_start)
    print(f"ZERO_FLOAT_ALL_PASS (AST={ast_counts}, elapsed~{elapsed}s)")


if __name__ == "__main__":
    main()
