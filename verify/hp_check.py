#!/usr/bin/env python3
"""
hp_check.py

Independent 50-digit mpmath verification of the integral formulas, contour
representations, multi-vertex residue formulas, Dirichlet-Simplex identities,
inflection points, phase transitions, and non-central section formulas in:

  "Integral Formulas, Inflection Dichotomies, and Phase Transitions for
   Slabs and Non-Central Sections of the Cross-Polytope"
  Author: Lluis Eriksson
"""

import mpmath as mp

mp.mp.dps = 50


def P_n_mp(n, s):
    """Exact polynomial P_n(s) = V_1(f_n, s / sqrt(n)) via positive J_m recurrence."""
    s = mp.mpf(s)
    M = (n - 1) // 2
    u = 1 - s * s
    J = s
    u_pow = mp.mpf(1)
    total = J
    c_ratio = mp.mpf(1)
    for m in range(1, M + 1):
        u_pow *= u
        J = (s * u_pow + 2 * m * J) / (2 * m + 1)
        c_ratio *= mp.mpf((n - 2 * m + 1) * (n - 2 * m)) / mp.mpf(4 * m * m)
        total += c_ratio * J
    return (mp.mpf(n) / mp.power(2, n - 1)) * total


def V1_residue_distinct(a, t):
    """Theorem 1 multi-vertex residue formula for distinct |a_k|."""
    n = len(a)
    t = mp.mpf(t)
    tail = mp.mpf(0)
    for k in range(n):
        ak = abs(mp.mpf(a[k]))
        if ak > t:
            prod = mp.mpf(1)
            for j in range(n):
                if j != k:
                    prod *= (ak * ak - mp.mpf(a[j]) ** 2)
            tail += mp.power(ak - t, n) * mp.power(ak, n - 2) / prod
    return 1 - tail


def A1_residue_distinct(a, t):
    """Theorem 1 multi-vertex section formula for distinct |a_k|."""
    n = len(a)
    t = mp.mpf(t)
    total = mp.mpf(0)
    for k in range(n):
        ak = abs(mp.mpf(a[k]))
        if ak > t:
            prod = mp.mpf(1)
            for j in range(n):
                if j != k:
                    prod *= (ak * ak - mp.mpf(a[j]) ** 2)
            total += mp.power(ak - t, n - 1) * mp.power(ak, n - 2) / prod
    return (mp.mpf(n) / 2) * total


def V1_fourier_integral(a, t):
    """Theorem 1 real Fourier integral for V_1(a, t) (all n >= 1, all t >= 0)."""
    n = len(a)
    t = mp.mpf(t)
    a2 = [mp.mpf(x) ** 2 for x in a]

    def integrand(u):
        if u == 0:
            return mp.mpf(0)
        z = mp.mpc(1, t * u)
        z2 = z * z
        u2 = u * u
        denom = mp.mpc(1, 0)
        for aj2 in a2:
            denom *= (z2 + aj2 * u2)
        val = mp.power(z, n - 1) / denom
        return -mp.im(val) / u

    # Split integral at u = 1, 5, 25 for fast 50-digit convergence
    val = mp.quad(integrand, [0, 1, 5, 25, mp.inf])
    return (2 / mp.pi) * val


def A1_fourier_integral(a, t):
    """Theorem 1 real Fourier integral for A_1(a, t) (all n >= 2)."""
    n = len(a)
    t = mp.mpf(t)
    a2 = [mp.mpf(x) ** 2 for x in a]

    def integrand(u):
        z = mp.mpc(1, t * u)
        z2 = z * z
        u2 = u * u
        denom = mp.mpc(1, 0)
        s = mp.mpc(0, 0)
        for aj2 in a2:
            fac = z2 + aj2 * u2
            denom *= fac
            s += 1 / fac
        val = (mp.power(z, n - 1) / denom) * (2 * z * s - mp.mpf(n - 1) / z)
        return mp.re(val)

    val = mp.quad(integrand, [0, 1, 5, 25, mp.inf])
    return val / mp.pi


def V1_contour_integral(a, t):
    """Theorem 1 Cauchy contour integral around {a_k : a_k > t} in Re(w) > t."""
    n = len(a)
    t = mp.mpf(t)
    a_abs = sorted([abs(mp.mpf(x)) for x in a])
    above = [x for x in a_abs if x > t]
    below = [x for x in a_abs if x <= t]
    if not above:
        return mp.mpf(1)
    left_bd = (below[-1] + above[0]) / 2 if below else t / 2
    left_bd = max(left_bd, (t + above[0]) / 2)
    right_bd = above[-1] + mp.mpf("0.12")
    center = (left_bd + right_bd) / 2
    rad = (right_bd - left_bd) / 2
    a2 = [x * x for x in a_abs]

    def integrand(theta):
        w = center + rad * mp.exp(mp.mpc(0, theta))
        dw = mp.mpc(0, 1) * rad * mp.exp(mp.mpc(0, theta))
        denom = mp.mpc(1, 0)
        for aj2 in a2:
            denom *= (w * w - aj2)
        return mp.power(w - t, n) * mp.power(w, n - 1) / denom * dw

    # Periodic trapezoidal rule on an analytic closed contour converges exponentially
    N_pts = 1500
    acc = mp.mpc(0, 0)
    step = 2 * mp.pi / N_pts
    for k in range(N_pts):
        acc += integrand(k * step)
    tail = (acc * step) / (mp.mpc(0, 1) * mp.pi)
    assert abs(mp.im(tail)) < mp.mpf("1e-35")
    return 1 - mp.re(tail)


def V1_f2_mp(n, t):
    u = mp.sqrt(2) * mp.mpf(t)
    return 1 - mp.power(1 - u, n - 1) * (1 + mp.mpf(n - 2) * u / 2)


def A1_f2_mp(n, t):
    u = mp.sqrt(2) * mp.mpf(t)
    return (mp.mpf(n) / (2 * mp.sqrt(2))) * mp.power(1 - u, n - 2) * (1 + mp.mpf(n - 2) * u)


def normalize(vec):
    norm = mp.sqrt(sum(mp.mpf(x) ** 2 for x in vec))
    return [mp.mpf(x) / norm for x in vec]


def check_theorem1():
    # 1a. Distinct-coordinate vectors across regions (1, 2, 3, full)
    cases = [
        (normalize([1, 2, 3]), mp.mpf("0.20")),       # n=3, all 3 > t
        (normalize([1, 2, 5]), mp.mpf("0.30")),       # n=3, 2 > t
        (normalize([1, 2, 10]), mp.mpf("0.50")),      # n=3, 1 > t
        (normalize([1, 2, 3, 4]), mp.mpf("0.30")),    # n=4, 3 > t
        (normalize([1, 2, 4, 6, 9]), mp.mpf("0.25")), # n=5, 3 > t
    ]
    for a, t in cases:
        v_res = V1_residue_distinct(a, t)
        v_fou = V1_fourier_integral(a, t)
        v_con = V1_contour_integral(a, t)
        assert abs(v_res - v_fou) < mp.mpf("1e-35"), f"Fourier V1 mismatch: {abs(v_res - v_fou)}"
        assert abs(v_res - v_con) < mp.mpf("1e-35"), f"Contour V1 mismatch: {abs(v_res - v_con)}"
        a_res = A1_residue_distinct(a, t)
        a_fou = A1_fourier_integral(a, t)
        assert abs(a_res - a_fou) < mp.mpf("1e-32"), f"Fourier A1 mismatch: {abs(a_res - a_fou)}"

    # 1b. Repeated-coordinate directions f_n and f_2 (where naive residue has poles!)
    for n in (3, 4, 5, 6):
        fn_vec = [1 / mp.sqrt(n)] * n
        t_val = mp.mpf("0.25")
        v_poly = P_n_mp(n, mp.sqrt(n) * t_val)
        v_fou = V1_fourier_integral(fn_vec, t_val)
        assert abs(v_poly - v_fou) < mp.mpf("1e-35"), f"f_{n} Fourier mismatch"

        f2_vec = [1 / mp.sqrt(2), 1 / mp.sqrt(2)] + [mp.mpf(0)] * (n - 2)
        t2 = mp.mpf("0.35")
        assert abs(V1_f2_mp(n, t2) - V1_fourier_integral(f2_vec, t2)) < mp.mpf("1e-35")
        assert abs(A1_f2_mp(n, t2) - A1_fourier_integral(f2_vec, t2)) < mp.mpf("1e-32")

    # 1c. Boundary case |a_j| = t (absolute convergence of V_1 Fourier integral!)
    a_bdry = normalize([3, 4, 5])
    t_bdry = a_bdry[1]  # exact tie a_2 = t
    v_res_b = V1_residue_distinct(a_bdry, t_bdry)
    v_fou_b = V1_fourier_integral(a_bdry, t_bdry)
    assert abs(v_res_b - v_fou_b) < mp.mpf("1e-35")
    print("[HP 1] Theorem 1 Fourier, Cauchy contour, residue, f_n, f_2 identities PASSED (error < 1e-32)")


def check_theorem3_asymptotics():
    # Verify exact O(delta^2) asymptotic jump:
    # V_1(f_n, 1/sqrt(n) - delta) - V_1(a^bdry(n, t), t) = n^2*(n-1)*(n-4)/2^{n+1} * delta^2 + O(delta^3)
    delta = mp.mpf("1e-10")
    for n in (4, 5, 6, 7, 8):
        t = 1 / mp.sqrt(n) - delta
        vf = P_n_mp(n, mp.sqrt(n) * t)
        a1 = mp.sqrt(1 - (n - 1) * t * t)
        vb = 1 - mp.power(a1 - t, n) * mp.power(a1, n - 2) / mp.power(1 - n * t * t, n - 1)
        ratio = (vf - vb) / (delta * delta)
        exact_coeff = mp.mpf(n * n * (n - 1) * (n - 4)) / mp.power(2, n + 1)
        assert abs(ratio - exact_coeff) < mp.mpf("1e-6"), f"Asymptotic mismatch n={n}: {ratio} vs {exact_coeff}"
    print("[HP 2] Theorem 3 O(delta^2) first-order phase-transition coefficient PASSED (n=4..8)")


def check_theorem4_and_6():
    # High-precision verification of c_tan, c_*, n=16 vs n=17 crossing, and A_1(f_2) > A_1(f_1)
    f_tan = lambda c: mp.erf(c / 2) + (c / (2 * mp.sqrt(mp.pi))) * mp.exp(-c * c / 4) - 1
    c_tan = mp.findroot(f_tan, mp.mpf("1.684"))
    assert abs(f_tan(c_tan)) < mp.mpf("1e-45")
    assert abs(c_tan - mp.mpf("1.6837644327847")) < mp.mpf("1e-12")

    f_star = lambda c: mp.erf(c / 2) - (1 - mp.exp(-c))
    c_star = mp.findroot(f_star, mp.mpf("2.376"))
    assert abs(f_star(c_star)) < mp.mpf("1e-45")
    assert abs(c_star - mp.mpf("2.3764284748848")) < mp.mpf("1e-12")

    for n, expected_sign in ((16, 1), (17, -1)):
        sn = mp.sqrt(n)
        tc = mp.findroot(
            lambda t: P_n_mp(n, sn * t) - (1 - mp.power(1 - t, n)),
            (mp.mpf("1.8") / n, mp.mpf("2.4") / n),
            solver="ridder",
        )
        gap = V1_f2_mp(n, tc) - (1 - mp.power(1 - tc, n))
        assert (gap > 0 and expected_sign > 0) or (gap < 0 and expected_sign < 0)

    # Verify A_1(f_2, t) = (1/2) d/dt V_1(f_2, t) and A_1(f_2, 3/(n+2)) > A_1(f_1, 3/(n+2)) for n=3..10
    for n in range(3, 11):
        t0 = mp.mpf(3) / mp.mpf(n + 2)
        deriv_check = mp.diff(lambda t: V1_f2_mp(n, t), t0) / 2
        assert abs(deriv_check - A1_f2_mp(n, t0)) < mp.mpf("1e-40")
        a1_f1 = (mp.mpf(n) / 2) * mp.power(1 - t0, n - 1)
        assert A1_f2_mp(n, t0) > a1_f1
    print("[HP 3] Theorems 4 & 6 (c_tan, c_*, n=16 vs 17, A_1(f_2) > A_1(f_1)) PASSED (50-digit precision)")


def main():
    check_theorem1()
    check_theorem3_asymptotics()
    check_theorem4_and_6()
    print("HP_ALL_PASS")


if __name__ == "__main__":
    main()
