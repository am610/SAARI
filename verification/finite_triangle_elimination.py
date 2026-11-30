"""Generate finite-triangle exterior conic chart numerators and resultant eliminants.

Implements the uniform exterior conic chart `(q, h, w)` and Newtonian Puiseux
marching of saari_equal_mass.tex (`A uniform exterior conic chart`), generating:
- `F_2, F_3, F_4, F_5` in `F_p[q, h, w]` and the boundary factors of `S(q, h) = h S_0(q)`,
- exact Sylvester angular-momentum eliminants `G_3, G_4, G_5` in `F_p[q, h]`
  with all boundary factors supported on `S` removed, and
- exact `22 x 22` fraction-free Bareiss Sylvester scale resultants `R_{34}, R_{35}`
  in `F_p[q]`, together with boundary-factor division and quotient `gcd` checks.
"""

from flint import nmod, nmod_mpoly_ctx, nmod_poly

from rectangle_pilot import require


class RatMod:
    """Reduced rational function `num / den` over `F_p(q, h, w)` backed by FLINT `nmod_mpoly`."""

    __slots__ = ("num", "den")

    def __init__(self, num, den=None):
        if den is None:
            self.num = num
            self.den = num.context().constant(1)
            return
        if num == 0:
            self.num = num
            self.den = num.context().constant(1)
            return
        g = num.gcd(den)
        if g != 1:
            num = num // g
            den = den // g
        lc = den.coeffs()[0]
        if lc != 1:
            mod_p = int(den.context().modulus())
            inv_lc = int(nmod(1, mod_p) / nmod(lc, mod_p))
            num = num * inv_lc
            den = den * inv_lc
        self.num = num
        self.den = den

    def __add__(self, other):
        if not isinstance(other, RatMod):
            other = RatMod(self.num.context().constant(int(other)))
        if self.num == 0:
            return other
        if other.num == 0:
            return self
        if self.den == other.den:
            return RatMod(self.num + other.num, self.den)
        g = self.den.gcd(other.den)
        d1 = self.den // g
        d2 = other.den // g
        return RatMod(self.num * d2 + other.num * d1, d1 * other.den)

    def __radd__(self, other):
        return self.__add__(other)

    def __neg__(self):
        return RatMod(-self.num, self.den)

    def __sub__(self, other):
        if not isinstance(other, RatMod):
            other = RatMod(self.num.context().constant(int(other)))
        return self.__add__(-other)

    def __rsub__(self, other):
        return (-self).__add__(other)

    def __mul__(self, other):
        if not isinstance(other, RatMod):
            c = int(other)
            if c == 0:
                return RatMod(self.num.context().constant(0))
            return RatMod(self.num * c, self.den)
        if self.num == 0 or other.num == 0:
            return RatMod(self.num.context().constant(0))
        g1 = self.num.gcd(other.den)
        g2 = other.num.gcd(self.den)
        return RatMod((self.num // g1) * (other.num // g2), (self.den // g2) * (other.den // g1))

    def __rmul__(self, other):
        return self.__mul__(other)

    def __truediv__(self, other):
        if not isinstance(other, RatMod):
            p = int(self.num.context().modulus())
            inv_c = int(nmod(1, p) / nmod(int(other), p))
            return RatMod(self.num * inv_c, self.den)
        return self * RatMod(other.den, other.num)


def generate_conic_chart_polynomials(prime, z_vals, mode):
    """Build `F_2, F_3, F_4, F_5` and denominator polynomials in `F_p[q, h, w]`."""
    F = lambda v: nmod(int(v) % prime, prime)
    ctx = nmod_mpoly_ctx.get(("q", "h", "w"), prime)
    q_var, h_var, w_var = ctx.gens()
    R_const = lambda v: RatMod(ctx.constant(int(F(v))))
    q = RatMod(q_var)
    h = RatMod(h_var)
    w = RatMod(w_var)
    ZERO = R_const(0)
    ONE = R_const(1)
    inv2 = F(1) / F(2)
    inv3 = F(1) / F(3)

    z1, z2, z3 = F(z_vals[0]), F(z_vals[1]), F(z_vals[2])
    require(z1 + z2 + z3 == 0, "Leading reciprocal roots must sum to zero")
    b1sq, b2sq, b3sq = F(1) / (z1 * z1), F(1) / (z2 * z2), F(1) / (z3 * z3)
    k1, k2, k3 = z1**3, z2**3, z3**3

    if mode == "proportional":
        dx0 = F(1)
        dx1 = (b3sq - b1sq - b2sq) / (F(2) * b1sq)
        dx2 = -dx0 - dx1
        dy0, dy1, dy2 = b1sq * dx0, b1sq * dx1, b1sq * dx2
    elif mode == "independent":
        raw_dy = [k1 * (k2 - k3), k2 * (k3 - k1), k3 * (k1 - k2)]
        raw_dx = [b1sq / raw_dy[0], b2sq / raw_dy[1], b3sq / raw_dy[2]]
        sc = F(1) / raw_dx[0]
        dx0, dx1, dx2 = raw_dx[0] * sc, raw_dx[1] * sc, raw_dx[2] * sc
        dy0, dy1, dy2 = raw_dy[0] / sc, raw_dy[1] / sc, raw_dy[2] / sc
    else:
        raise ValueError(f"Unknown profile mode: {mode}")

    def diffs_to_centered(d0, d1):
        c0 = (-F(2) * d0 - d1) * inv3
        c1 = c0 + d0
        c2 = c1 + d1
        return [c0, c1, c2]

    X0_f = diffs_to_centered(dx0, dx1)
    Y0_f = diffs_to_centered(dy0, dy1)
    k_mat = [[F(0), k1, k3], [k1, F(0), k2], [k3, k2, F(0)]]
    DX0_f = [sum(k_mat[i][j] * (X0_f[j] - X0_f[i]) for j in range(3) if j != i) for i in range(3)]
    DY0_f = [sum(k_mat[i][j] * (Y0_f[j] - Y0_f[i]) for j in range(3) if j != i) for i in range(3)]
    B_pair = sum(X0_f[i] * Y0_f[i] for i in range(3))
    c_param = (X0_f[2] - X0_f[0]) / (X0_f[2] - X0_f[1])
    require(c_param != F(0) and c_param != F(1), "Invalid conic parameter c")

    X0 = [R_const(v) for v in X0_f]
    Y0 = [R_const(v) for v in Y0_f]
    ea = [R_const(1), R_const(-1), ZERO]
    eb = [ZERO, R_const(1), R_const(-1)]

    denom = ONE - int(c_param) * (q * q)
    u_ext = (int(F(2) * c_param) * q - int(c_param) * (q * q) - ONE) / denom
    v_ext = (ONE + int(c_param) * (q * q) - int(F(2)) * q) / denom
    b_ext = (h * h) * (u_ext * u_ext - ONE) / int(X0_f[2] - X0_f[0])
    a_ext = R_const(X0_f[2]) + (h * h) / b_ext

    ext_len = [h * u_ext, h * v_ext, h]
    ext_k = [ONE / length for length in ext_len]

    mu = F(3) / F(4)
    Vp_val = w / (b_ext * int(mu))
    Vm_val = (-R_const(B_pair) - w) / (a_ext * int(mu))

    N = 7
    X = [None] * N
    Y = [None] * N
    Wp = [ZERO] * N
    Wm = [ZERO] * N
    X[0] = X0[:]
    Y[0] = Y0[:]
    Wp[0], Wm[0] = a_ext, b_ext
    Wp[2], Wm[2] = Vp_val, Vm_val
    X[1] = [R_const(-F(4) * v) for v in DX0_f]
    Y[1] = [R_const(F(4) * inv3 * v) for v in DY0_f]

    def ps_mul(A_seq, B_seq, M):
        out = []
        for m in range(M):
            acc = ZERO
            for j in range(m + 1):
                acc = acc + A_seq[j] * B_seq[m - j]
            out.append(acc)
        return out

    def ps_inv_pow(S_seq, lead_inv, alpha, M):
        invS0 = ONE / S_seq[0]
        u_seq = [S_seq[m] * invS0 for m in range(M)]
        g = [ZERO] * M
        g[0] = ONE
        for m in range(1, M):
            acc = ZERO
            for j in range(m):
                coeff = int(F(j) + inv2 * F(m - j))
                acc = acc + (g[j] * u_seq[m - j]) * coeff
            g[m] = (-acc) / int(F(m))
        g1 = [lead_inv * val for val in g]
        if alpha == 1:
            return g1
        return ps_mul(ps_mul(g1, g1, M), g1, M)

    edges_int = [(0, 1, R_const(z1)), (1, 2, R_const(z2)), (2, 0, R_const(z3))]

    def int_forces_and_pot(M):
        Fp = [[ZERO] * 3 for _ in range(M)]
        Fm = [[ZERO] * 3 for _ in range(M)]
        U_in = [ZERO] * M
        for i, j, zij in edges_int:
            dX = [X[m][j] - X[m][i] for m in range(M)]
            dY = [Y[m][j] - Y[m][i] for m in range(M)]
            prod_XY = ps_mul(dX, dY, M)
            inv_r1 = ps_inv_pow(prod_XY, zij, 1, M)
            inv_r3 = ps_inv_pow(prod_XY, zij, 3, M)
            for m in range(M):
                U_in[m] = U_in[m] + inv_r1[m]
            tp = ps_mul(dX, inv_r3, M)
            tm = ps_mul(dY, inv_r3, M)
            for m in range(M):
                Fp[m][i] = Fp[m][i] + tp[m]
                Fp[m][j] = Fp[m][j] - tp[m]
                Fm[m][i] = Fm[m][i] + tm[m]
                Fm[m][j] = Fm[m][j] - tm[m]
        return Fp, Fm, U_in

    def ext_forces_and_pot(M):
        Fp_i4 = [[ZERO] * M for _ in range(3)]
        Fm_i4 = [[ZERO] * M for _ in range(3)]
        U_ex = [ZERO] * M
        for i in range(3):
            dWp = [Wp[m] - X[m][i] for m in range(M)]
            dWm = [Wm[m] - (Y[m - 2][i] if m >= 2 else ZERO) for m in range(M)]
            sq = ps_mul(dWp, dWm, M)
            inv_r1 = ps_inv_pow(sq, ext_k[i], 1, M)
            inv_r3 = ps_inv_pow(sq, ext_k[i], 3, M)
            for m in range(M):
                U_ex[m] = U_ex[m] + inv_r1[m]
            tp = ps_mul(dWp, inv_r3, M)
            tm = ps_mul(dWm, inv_r3, M)
            for m in range(M):
                Fp_i4[i][m] = tp[m]
                Fm_i4[i][m] = tm[m]
        ddot_Wp = [-(Fp_i4[0][m] + Fp_i4[1][m] + Fp_i4[2][m]) * int(F(4) * inv3) for m in range(M)]
        ddot_Wm = [-(Fm_i4[0][m] + Fm_i4[1][m] + Fm_i4[2][m]) * int(F(4) * inv3) for m in range(M)]
        sum_p = [(Fp_i4[0][m] + Fp_i4[1][m] + Fp_i4[2][m]) * int(inv3) for m in range(M)]
        sum_m = [(Fm_i4[0][m] + Fm_i4[1][m] + Fm_i4[2][m]) * int(inv3) for m in range(M)]
        F_ext_p = [[Fp_i4[i][m] - sum_p[m] for i in range(3)] for m in range(M)]
        F_ext_m = [[Fm_i4[i][m] - sum_m[m] for i in range(3)] for m in range(M)]
        return ddot_Wp, ddot_Wm, F_ext_p, F_ext_m, U_ex

    _, Fm2, _ = int_forces_and_pot(2)
    ddot_Wp0, ddot_Wm0, _, F_ext_m0, _ = ext_forces_and_pot(1)
    Y[2] = [(Fm2[1][i] + F_ext_m0[0][i]) * int(inv2) for i in range(3)]
    Wp[4] = ddot_Wp0[0] * int(inv2)
    Wm[4] = ddot_Wm0[0] * int(inv2)

    X[2] = [ZERO, ZERO, ZERO]
    _, _, U_in3 = int_forces_and_pot(3)
    _, _, _, _, U_ex2 = ext_forces_and_pot(2)
    v0_U = U_in3[2] + U_ex2[1]
    v0_I = (
        sum((X[0][i] * Y[2][i] + X[1][i] * Y[1][i] for i in range(3)), ZERO)
        + (Wp[0] * Wm[4] + Wp[2] * Wm[2] + Wp[4] * Wm[0]) * int(mu)
    )

    m00 = int(Y0_f[0] - Y0_f[1])
    m01 = int(Y0_f[1] - Y0_f[2])
    X[2] = ea
    _, _, U_in3_a = int_forces_and_pot(3)
    va_U = (U_in3_a[2] + U_ex2[1]) - v0_U
    X[2] = eb
    _, _, U_in3_b = int_forces_and_pot(3)
    vb_U = (U_in3_b[2] + U_ex2[1]) - v0_U
    require(va_U.den == 1 and vb_U.den == 1, "Linear [tau] U system had non-scalar coefficients")
    m10 = int(va_U.num.coeffs()[0]) if va_U.num != 0 else 0
    m11 = int(vb_U.num.coeffs()[0]) if vb_U.num != 0 else 0
    detM = F(m00 * m11 - m01 * m10)
    require(detM != 0, "Linear system for X_2 is singular")
    inv_detM = F(1) / detM
    ca = ((-v0_I) * int(F(m11)) - (-v0_U) * int(F(m01))) * int(inv_detM)
    cb = ((-v0_U) * int(F(m00)) - (-v0_I) * int(F(m10))) * int(inv_detM)
    X[2] = [ca, cb - ca, -cb]

    for k in range(3, N):
        Fpk, Fmk, _ = int_forces_and_pot(k)
        ddot_Wpk, ddot_Wmk, F_ext_pk, F_ext_mk, _ = ext_forces_and_pot(k - 1)
        sc_X = int(F(4) / F(k * (k - 2)))
        sc_Y = int(F(4) / F((k + 2) * k))
        X[k] = [(Fpk[k - 1][i] + (F_ext_pk[k - 4][i] if k >= 4 else ZERO)) * sc_X for i in range(3)]
        Y[k] = [(Fmk[k - 1][i] + F_ext_mk[k - 2][i]) * sc_Y for i in range(3)]
        if k + 2 < N:
            Wp[k + 2] = ddot_Wpk[k - 2] * sc_Y
            Wm[k + 2] = ddot_Wmk[k - 2] * sc_Y

    _, _, U_in_full = int_forces_and_pot(N)
    _, _, _, _, U_ex_full = ext_forces_and_pot(N - 1)
    U_rats = [U_in_full[m + 1] + U_ex_full[m] for m in (2, 3, 4, 5)]
    F_polys = [r.num for r in U_rats]
    D_polys = [r.den for r in U_rats]
    return ctx, F_polys, D_polys


def sylvester_resultant_w(A, B, ctx2):
    """Resultant of `A, B` in `F_p[q, h][w]` with respect to `w`."""
    degA = A.degrees()[2]
    degB = B.degrees()[2]
    cA = [ctx2.constant(0) for _ in range(degA + 1)]
    cB = [ctx2.constant(0) for _ in range(degB + 1)]
    dA = [{} for _ in range(degA + 1)]
    for (eq, eh, ew), coeff in zip(A.monoms(), A.coeffs()):
        dA[ew][(eq, eh)] = coeff
    for ew in range(degA + 1):
        if dA[ew]:
            cA[ew] = ctx2.from_dict(dA[ew])
    dB = [{} for _ in range(degB + 1)]
    for (eq, eh, ew), coeff in zip(B.monoms(), B.coeffs()):
        dB[ew][(eq, eh)] = coeff
    for ew in range(degB + 1):
        if dB[ew]:
            cB[ew] = ctx2.from_dict(dB[ew])
    require(degA == 2, f"Expected deg_w(F_2) == 2, got {degA}")
    a2, a1, a0 = cA[2], cA[1], cA[0]
    if degB == 2:
        b2, b1, b0 = cB[2], cB[1], cB[0]
        return (a2 * b0 - a0 * b2) ** 2 - (a2 * b1 - a1 * b2) * (a1 * b0 - a0 * b1)
    require(degB == 4, f"Unexpected deg_w == {degB}")
    M = [[ctx2.constant(0)] * 6 for _ in range(6)]
    for i in range(4):
        M[i][i] = a2
        M[i][i + 1] = a1
        M[i][i + 2] = a0
    for i in range(2):
        for j in range(5):
            M[4 + i][j + i] = cB[4 - j]
    prev = ctx2.constant(1)
    sign = 1
    for k in range(5):
        if M[k][k] == 0:
            for r in range(k + 1, 6):
                if M[r][k] != 0:
                    M[k], M[r] = M[r], M[k]
                    sign = -sign
                    break
        piv = M[k][k]
        for i in range(k + 1, 6):
            for j in range(k + 1, 6):
                num = M[i][j] * piv - M[i][k] * M[k][j]
                M[i][j] = num // prev if k > 0 else num
        prev = piv
    return M[5][5] * sign


def eliminate_w_and_h(prime, z_vals, mode):
    """Compute `(G_3, G_4, G_5)`, `(R_{34}, R_{35})`, boundary factors, and quotients mod `prime`."""
    _, F_polys, D_polys = generate_conic_chart_polynomials(prime, z_vals, mode)
    ctx2 = nmod_mpoly_ctx.get(("q", "h"), prime)
    _, h2 = ctx2.gens()

    S_factors = []
    for dp in D_polys:
        dd = {(eq, eh): c for (eq, eh, _), c in zip(dp.monoms(), dp.coeffs())}
        poly2 = ctx2.from_dict(dd)
        for fac, _ in poly2.factor()[1]:
            if all(fac != existing for existing in S_factors):
                S_factors.append(fac)
    if all(h2 != f for f in S_factors):
        S_factors.append(h2)

    G_list = []
    for Fj in F_polys[1:]:
        rawG = sylvester_resultant_w(F_polys[0], Fj, ctx2)
        for sf in S_factors:
            while rawG != 0:
                quo, rem = divmod(rawG, sf)
                if rem == 0:
                    rawG = quo
                else:
                    break
        G_list.append(rawG)

    def poly2_to_qh_coeffs(G):
        deg_q, deg_h = G.degrees()
        buckets = [[0] * (deg_q + 1) for _ in range(deg_h + 1)]
        for (eq, eh), c in zip(G.monoms(), G.coeffs()):
            buckets[eh][eq] = int(c)
        return [nmod_poly(b, prime) for b in buckets]

    cG3 = poly2_to_qh_coeffs(G_list[0])
    cG4 = poly2_to_qh_coeffs(G_list[1])
    cG5 = poly2_to_qh_coeffs(G_list[2])
    require(len(cG3) == 9 and len(cG4) == 15 and len(cG5) == 15,
            "Unexpected h-degrees in G_3, G_4, G_5")

    def bareiss_sylvester_h(cA, cB):
        zero_p = nmod_poly([], prime)
        M = [[zero_p] * 22 for _ in range(22)]
        for i in range(14):
            for j in range(9):
                M[i][i + j] = cA[8 - j]
        for i in range(8):
            for j in range(15):
                M[14 + i][i + j] = cB[14 - j]
        prev = nmod_poly([1], prime)
        sign = 1
        for k in range(21):
            if M[k][k] == zero_p:
                for r in range(k + 1, 22):
                    if M[r][k] != zero_p:
                        M[k], M[r] = M[r], M[k]
                        sign = -sign
                        break
            piv = M[k][k]
            for i in range(k + 1, 22):
                mik = M[i][k]
                for j in range(k + 1, 22):
                    num = M[i][j] * piv - mik * M[k][j]
                    if k > 0:
                        quo, rem = divmod(num, prev)
                        require(rem == zero_p, "Inexact Bareiss division")
                        M[i][j] = quo
                    else:
                        M[i][j] = num
            prev = piv
        return M[21][21] * (sign % prime)

    R34 = bareiss_sylvester_h(cG3, cG4)
    R35 = bareiss_sylvester_h(cG3, cG5)

    S0_uni = []
    for sf in S_factors:
        if sf == h2:
            continue
        dq, dh = sf.degrees()
        require(dh == 0, "Unexpected h-dependent factor in S_0(q)")
        cs = [0] * (dq + 1)
        for (eq, _), c in zip(sf.monoms(), sf.coeffs()):
            cs[eq] = int(c)
        S0_uni.append(nmod_poly(cs, prime))

    return {
        "F_degrees": [fp.degrees() for fp in F_polys],
        "G_degrees": [ gp.degrees() for gp in G_list ],
        "R34": R34,
        "R35": R35,
        "S0_factors": S0_uni,
    }


def main():
    for label, prime, z_vals, mode in (
        ("golden mod 89", 89, (1, 10, -11), "proportional"),
        ("independent mod 113", 113, (1, 100, -101), "independent"),
    ):
        _, F_polys, _ = generate_conic_chart_polynomials(prime, z_vals, mode)
        degs = [fp.degrees() for fp in F_polys]
        print(f"PASS  {label}: generated F_2..F_5 with (q, h, w) degrees {degs}.")


if __name__ == "__main__":
    main()
