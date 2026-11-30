"""Verify leading reciprocal profiles and initial jet recurrences at a finite triangular zero.

Checks the symbolic profile classifications and conservation equations of
saari_equal_mass.tex (Section `sec:d1-exclusion-all-degrees` / supplement
`sec:simple-finite-zeros` and `sec:cubic-root-finite-triangle`):
1. Clearing identities `-q^2 (q^6 + 8 q^3 s^2 + 9 s^4)` and `q (q^3 + 8 s^2)`
   restricting `q^3 / s^2` to `{0, -8, -4 + sqrt(7), -4 - sqrt(7)}`.
2. Cubic-root profile (`q = 0`) over `Q(omega)`: verifies `X(0) = Y(0) = x`,
   `X_1 = 12 x`, `Y_1 = -4 x`, `[tau] U = -3/2 A + 21/4 b Xi = 0` (`A = 7/2 b Xi`),
   and `L^2 / I = U - 7/2 b Xi`.
3. Golden-ratio profile (`q^3 / s^2 = -8`) over `Q(phi)`: verifies linear
   independence of `y, D y` and nonvanishing of `C = -4 <D x, D y> / 3`.
4. Independent-column profiles (`q^3 / s^2 = -4 +- sqrt(7)`): verifies the
   degree-12 irreducible polynomial `P(A)`, the first force resonance, linear
   independence of `y, D y`, and nonvanishing of `C = -4 <D x, D y> / 3`.
"""

import sympy as sp

from rectangle_pilot import require


INDEPENDENT_MINPOLY_COEFFS = (1, 6, 13, 10, -5, -14, -13, -14, -5, 10, 13, 6, 1)


def centered_from_cyclic_diffs(d0, d1):
    c0 = (-2 * d0 - d1) / 3
    c1 = c0 + d0
    c2 = c1 + d1
    return (c0, c1, c2)


def internal_accel_operator(k_vals, vec):
    k1, k2, k3 = k_vals
    k_mat = ((0, k1, k3), (k1, 0, k2), (k3, k2, 0))
    return tuple(
        sum(k_mat[i][j] * (vec[j] - vec[i]) for j in range(3) if j != i)
        for i in range(3)
    )


def verify_clearing_identities():
    z1, z2 = sp.symbols("z1 z2")
    z3 = -z1 - z2
    q = sp.expand(z1 * z2 + z2 * z3 + z3 * z1)
    s = sp.expand(z1 * z2 * z3)
    k1, k2, k3 = z1**3, z2**3, z3**3
    distinct_num = sp.expand(
        z2**5 * z3**5 * (k3 - k1) * (k1 - k2)
        + z3**5 * z1**5 * (k1 - k2) * (k2 - k3)
        + z1**5 * z2**5 * (k2 - k3) * (k3 - k1)
    )
    distinct_expected = sp.expand(-q**2 * (q**6 + 8 * q**3 * s**2 + 9 * s**4))
    require(distinct_num == distinct_expected, "Distinct-cube clearing identity failed")

    heron_num = sp.expand(
        2 * ((z2 * z3) ** 4 + (z3 * z1) ** 4 + (z1 * z2) ** 4)
        - ((z2 * z3) ** 2 + (z3 * z1) ** 2 + (z1 * z2) ** 2) ** 2
    )
    heron_expected = sp.expand(q * (q**3 + 8 * s**2))
    require(heron_num == heron_expected, "Degenerate-Heron clearing identity failed")


def verify_cubic_root_profile():
    w = sp.Symbol("w")
    minpoly = sp.Poly(w**2 + w + 1, w)

    def red(expr):
        num, den = sp.cancel(sp.expand(expr)).as_numer_denom()
        require(sp.degree(den, w) == 0, "Unexpected denominator in Q(omega)")
        return sp.Poly(num, w).rem(minpoly).as_expr() / den

    x = centered_from_cyclic_diffs(sp.Integer(1), w)
    require(all(red(v) == 0 for v in (sum(x), sum(xi * xi for xi in x))),
            "Cubic-root triple center or isotropy failed")
    dx = internal_accel_operator((1, 1, 1), x)
    require(all(red(dx[i] + 3 * x[i]) == 0 for i in range(3)),
            "Cubic-root leading internal acceleration must be -3 I")
    x1 = tuple(-4 * v for v in dx)
    y1 = tuple(sp.Rational(4, 3) * v for v in dx)
    require(all(red(x1[i] - 12 * x[i]) == 0 and red(y1[i] + 4 * x[i]) == 0 for i in range(3)),
            "Unexpected X_1, Y_1 on cubic-root profile")

    A, b, Xi, U, L2_over_I = sp.symbols("A b Xi U L2_over_I")
    tau1_U = -sp.Rational(3, 2) * (A + b * Xi / 2) + 6 * b * Xi
    require(sp.expand(tau1_U - (-sp.Rational(3, 2) * A + sp.Rational(21, 4) * b * Xi)) == 0,
            "Unexpected [tau] U formula on cubic-root profile")
    A_sol = sp.solve(tau1_U, A)[0]
    require(A_sol == sp.Rational(7, 2) * b * Xi, "Unexpected A = 7/2 b Xi relation")
    tau4_I = (A_sol + b * Xi / 2) + (L2_over_I - (U + b * Xi) + b * Xi / 2)
    require(sp.solve(tau4_I, L2_over_I)[0] == U - sp.Rational(7, 2) * b * Xi,
            "Unexpected L^2 / I = U - 7/2 b Xi relation")


def verify_golden_profile():
    phi = sp.Symbol("phi")
    minpoly = sp.Poly(phi**2 - phi - 1, phi)

    def red(expr):
        num, den = sp.cancel(sp.expand(expr)).as_numer_denom()
        if sp.degree(den, phi) > 0:
            inv_den, _, gcd_p = sp.Poly(den, phi, domain=sp.QQ).gcdex(sp.Poly(minpoly, phi, domain=sp.QQ))
            require(gcd_p.degree() == 0, "Singular denominator in Q(phi)")
            expr = sp.expand(num * inv_den.as_expr() / gcd_p.as_expr())
            num, den = sp.cancel(expr).as_numer_denom()
        return sp.Poly(num, phi, domain=sp.QQ).rem(sp.Poly(minpoly, phi, domain=sp.QQ)).as_expr() / den

    z_vals = (sp.Integer(1), phi, -1 - phi)
    q = red(z_vals[0] * z_vals[1] + z_vals[1] * z_vals[2] + z_vals[2] * z_vals[0])
    s = red(z_vals[0] * z_vals[1] * z_vals[2])
    require(red(q**3 + 8 * s**2) == 0, "Golden reciprocal roots must satisfy q^3 + 8 s^2 = 0")

    b_sq = tuple(red(1 / z**2) for z in z_vals)
    dx0 = sp.Integer(1)
    dx1 = red((b_sq[2] - b_sq[0] - b_sq[1]) / (2 * b_sq[0]))
    x = tuple(red(v) for v in centered_from_cyclic_diffs(dx0, dx1))
    y = tuple(red(b_sq[0] * v) for v in x)
    k_vals = tuple(red(z**3) for z in z_vals)
    dx = tuple(red(v) for v in internal_accel_operator(k_vals, x))
    dy = tuple(red(v) for v in internal_accel_operator(k_vals, y))

    wedge_y_dy = red((y[0] - y[1]) * (dy[1] - dy[2]) - (y[1] - y[2]) * (dy[0] - dy[1]))
    C_val = red(-sp.Rational(4, 3) * sum(dx[i] * dy[i] for i in range(3)))
    require(wedge_y_dy != 0, "y and D y must be linearly independent on golden profile")
    require(C_val != 0, "C = -4 <D x, D y> / 3 must be nonzero on golden profile")


def verify_independent_profile():
    A = sp.Symbol("A")
    raw_poly = sp.Poly(
        ((1 + A + A**2) ** 3 - 4 * A**2 * (1 + A) ** 2) ** 2 - 7 * A**4 * (1 + A) ** 4,
        A,
        domain=sp.ZZ,
    )
    expected_minpoly = sp.Poly(
        sum(c * A ** (12 - i) for i, c in enumerate(INDEPENDENT_MINPOLY_COEFFS)),
        A,
        domain=sp.ZZ,
    )
    require(raw_poly == expected_minpoly, "Degree-12 independent profile polynomial mismatch")
    require(expected_minpoly.is_irreducible, "P(A) must be irreducible over Q")

    minpoly_q = sp.Poly(expected_minpoly.as_expr(), A, domain=sp.QQ)

    def red(expr):
        num, den = sp.cancel(sp.expand(expr)).as_numer_denom()
        if sp.degree(den, A) > 0:
            inv_den, _, gcd_p = sp.Poly(den, A, domain=sp.QQ).gcdex(minpoly_q)
            require(gcd_p.degree() == 0, "Singular denominator in Q[A]/(P)")
            num = sp.expand(num * inv_den.as_expr())
            den = gcd_p.as_expr()
        return sp.Poly(num, A, domain=sp.QQ).rem(minpoly_q).as_expr() / den

    z_vals = (sp.Integer(1), A, -1 - A)
    q = red(z_vals[0] * z_vals[1] + z_vals[1] * z_vals[2] + z_vals[2] * z_vals[0])
    s = red(z_vals[0] * z_vals[1] * z_vals[2])
    require(red(q**6 + 8 * q**3 * s**2 + 9 * s**4) == 0,
            "Roots in Q[A]/(P) must satisfy q^6 + 8 q^3 s^2 + 9 s^4 = 0")

    k_vals = tuple(red(z**3) for z in z_vals)
    b_sq = tuple(red(1 / z**2) for z in z_vals)
    raw_dy = (
        red(k_vals[0] * (k_vals[1] - k_vals[2])),
        red(k_vals[1] * (k_vals[2] - k_vals[0])),
        red(k_vals[2] * (k_vals[0] - k_vals[1])),
    )
    require(red(sum(raw_dy)) == 0, "Oriented resonance weights must sum to zero")
    raw_dx = tuple(red(b_sq[i] / raw_dy[i]) for i in range(3))
    require(red(sum(raw_dx)) == 0, "Leading plus edge differences must sum to zero over Q[A]/(P)")

    scale = red(1 / raw_dx[0])
    dx_diffs = tuple(red(v * scale) for v in raw_dx)
    dy_diffs = tuple(red(v / scale) for v in raw_dy)
    x = tuple(red(v) for v in centered_from_cyclic_diffs(dx_diffs[0], dx_diffs[1]))
    y = tuple(red(v) for v in centered_from_cyclic_diffs(dy_diffs[0], dy_diffs[1]))
    dx = tuple(red(v) for v in internal_accel_operator(k_vals, x))
    dy = tuple(red(v) for v in internal_accel_operator(k_vals, y))

    # Check resonance equality on the three oriented edges
    edge_terms = []
    for i in range(3):
        xi = dx_diffs[i]
        yi = dy_diffs[i]
        dxi = red(dx[(i + 1) % 3] - dx[i])
        dyi = red(dy[(i + 1) % 3] - dy[i])
        edge_terms.append(red(2 * k_vals[i] * (yi * dxi - xi * dyi) / yi))
    require(red(edge_terms[0] - edge_terms[1]) == 0 and red(edge_terms[1] - edge_terms[2]) == 0,
            "First force resonance failed over Q[A]/(P)")

    wedge_y_dy = red((y[0] - y[1]) * (dy[1] - dy[2]) - (y[1] - y[2]) * (dy[0] - dy[1]))
    C_val = red(-sp.Rational(4, 3) * sum(dx[i] * dy[i] for i in range(3)))
    require(wedge_y_dy != 0, "y and D y must be linearly independent over Q[A]/(P)")
    require(C_val != 0, "C = -4 <D x, D y> / 3 must be nonzero over Q[A]/(P)")


def main():
    verify_clearing_identities()
    print("PASS  Finite-triangle clearing identities (-q^2(q^6 + 8 q^3 s^2 + 9 s^4) and q(q^3 + 8 s^2)).")
    verify_cubic_root_profile()
    print("PASS  Cubic-root profile (q = 0) initial recurrence: A = 7/2 b Xi, L^2 / I = U - 7/2 b Xi.")
    verify_golden_profile()
    print("PASS  Golden-ratio profile over Q(phi): y, D y independent and C != 0.")
    verify_independent_profile()
    print("PASS  Independent-column profile over Q[A]/(P): P irreducible (deg 12), resonance, and C != 0.")


if __name__ == "__main__":
    main()
