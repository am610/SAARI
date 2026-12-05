"""Certify rigidity at the equal-mass isosceles and collinear configurations.

Compute homogeneous velocity rank witnesses in residue fields. Linearization
at the corresponding circular solutions and geometry symmetries bound the
characteristic-zero ranks, allowing the witnesses to lift.
Run with requirements.txt and requirements-audit.txt installed.
"""

import argparse
from itertools import combinations
import json
try:
    from math import comb
except ImportError:  # Python < 3.8 compatibility
    import sympy as _sp
    def comb(n, k):
        return int(_sp.binomial(n, k))
from pathlib import Path

from flint import nmod_mat, nmod_mpoly_ctx
import sympy as sp

from macaulay_certificate import homogeneous_monomials, macaulay_matrix
from rectangle_pilot import require


SHAPE = sp.symbols("a b c d")
ORDER = 9
DEGREE = 11
ISOSCELES_PRIME = 107
ISOSCELES_RESIDUE = (33, 45)
COLLINEAR_PRIME = 101
COLLINEAR_RESIDUE = 30


def polynomial_interval(polynomial, bounds):
    lower = upper = sp.S.Zero
    for coefficient in polynomial.all_coeffs():
        products = [value * endpoint for value in (lower, upper) for endpoint in bounds]
        lower, upper = coefficient + min(products), coefficient + max(products)
    return lower, upper


def isosceles_geometry_certificate():
    """Recover the physical embedding and check the residue-field map."""
    z, t, u = sp.symbols("z t u")
    force_numerator = (t - 2) * (t + 1) + (2 + t) * z**3
    relation = force_numerator**2 * (z**2 + (1 - t)**2)**3 - 64 * z**6 * t**4
    even = sp.Poly((relation + relation.subs(t, -t)) / 2, t)
    odd = sp.Poly((relation - relation.subs(t, -t)) / 2, t).exquo(sp.Poly(t, t))
    even_u = sum(coefficient * u**(power // 2) for (power,), coefficient in even.terms())
    odd_u = sum(coefficient * u**(power // 2) for (power,), coefficient in odd.terms())
    subresultants = sp.subresultants(odd_u, even_u, u)
    require([sp.degree(polynomial, u) for polynomial in subresultants] == [5, 4, 3, 2, 1, 0],
            "Unexpected degrees in the isosceles elimination")
    factors = sp.factor_list(subresultants[-1], z)[1]
    [minimal] = [sp.Poly(factor, z, domain=sp.ZZ) for factor, power in factors
                 if sp.degree(factor, z) == 37 and power == 1]
    require(minimal.is_monic and minimal.is_irreducible, "The Albouy factor must define a field")
    require(all(not sp.Poly(sp.LC(sp.Poly(polynomial, u)), z).rem(minimal).is_zero
                for polynomial in (odd_u, even_u)), "A defining polynomial loses its degree")
    a, b = (sp.Poly(coefficient, z, domain=sp.ZZ).rem(minimal)
            for coefficient in sp.Poly(subresultants[-2], u).all_coeffs())

    # At either prime a(z) is a unit. With a simple root modulo 103,
    # Hensel's lemma gives an embedding of Q(z) into Q_103. The unit
    # -b(z)/a(z) has nonsquare residue there, so t**2=-b(z)/a(z) is irreducible.
    z0, t0 = ISOSCELES_RESIDUE
    for prime, root, t_squared in ((103, 94, 40), (ISOSCELES_PRIME, z0, t0**2 % ISOSCELES_PRIME)):
        require(minimal.eval(root) % prime == 0 and minimal.diff().eval(root) % prime != 0,
                "The proposed residue must be a simple root of the minimal polynomial")
        require(a.eval(root) % prime != 0 and (a.eval(root) * t_squared + b.eval(root)) % prime == 0,
                "The proposed residue does not satisfy the isosceles quadratic")
    require(sp.legendre_symbol(40, 103) == -1, "The quadratic extension must be irreducible")

    z_bounds = (sp.Rational(1714000, 10**6), sp.Rational(1714001, 10**6))
    require(minimal.count_roots(*z_bounds) == 1, "The physical base root was not isolated")
    narrow_z = minimal.refine_root(*z_bounds, eps=sp.Rational(1, 10**30))
    a_bounds = polynomial_interval(a, narrow_z)
    b_bounds = polynomial_interval(-b, narrow_z)
    require(a_bounds[0] * a_bounds[1] > 0, "The subresultant leading coefficient may vanish")
    ratios = [numerator / denominator for numerator in b_bounds for denominator in a_bounds]
    t_bounds = (sp.Rational(2114748, 10**6), sp.Rational(2114750, 10**6))
    require(t_bounds[0]**2 < min(ratios) <= max(ratios) < t_bounds[1]**2,
            "The positive isosceles shape parameter was not isolated")
    lower, upper = t_bounds
    require(lower > 2 and (lower + 2) * (lower - 1) > (upper - 2) * z_bounds[1]**3,
            "Squaring the pair force equations may have changed a force sign")
    return {
        "base_degree": minimal.degree(),
        "field_degree": 2 * minimal.degree(),
        "base_polynomial_coefficients_descending": list(map(int, minimal.all_coeffs())),
        "base_root_interval": list(map(str, z_bounds)),
        "positive_axis_parameter_interval": list(map(str, t_bounds)),
        "nonsquare_residue": {"prime": 103, "z": 94, "t_squared": 40},
        "matrix_residue": {"prime": ISOSCELES_PRIME, "z": z0, "t": t0},
    }


def collinear_geometry_certificate():
    s = sp.Symbol("s")
    force = 1/(4*s**2) - s/4 + (1-s)/(1+s)**2 - (1+s)/(1-s)**2
    minimal = sp.Poly(sp.cancel(force).as_numer_denom()[0], s).monic()
    bounds = (sp.Rational(37, 117), sp.Rational(31, 98))
    require(minimal.is_irreducible and minimal.count_roots(0, 1) == minimal.count_roots(*bounds) == 1,
            "The collinear shape polynomial or its physical root did not verify")
    require(minimal.eval(COLLINEAR_RESIDUE) % COLLINEAR_PRIME == 0
            and minimal.diff().eval(COLLINEAR_RESIDUE) % COLLINEAR_PRIME != 0,
            "The proposed collinear residue is not a simple root")
    return {
        "field_degree": minimal.degree(),
        "base_polynomial_coefficients_descending": list(map(int, minimal.all_coeffs())),
        "inner_radius_interval": list(map(str, bounds)),
        "matrix_residue": {"prime": COLLINEAR_PRIME, "s": COLLINEAR_RESIDUE},
    }


def isosceles_residue(prime, z, t):
    def inverse(value):
        return pow(value % prime, -1, prime)

    half, quarter = inverse(2), inverse(4)
    nu = (inverse(z)**3 - 1) * inverse(t)**2 % prime
    gamma = (inverse(z)**3 - nu) % prime
    positions = (((t-2)*quarter, 0), ((t+2)*quarter, 0), (-t*quarter, z*half), (-t*quarter, -z*half))
    modes = (((1, 0), (0, 0), (-half, -(t-1)*inverse(2*z)), (-half, (t-1)*inverse(2*z))),
             ((0, 0), (1, 0), (-half, -(t+1)*inverse(2*z)), (-half, (t+1)*inverse(2*z))))
    affine_relation = (-t - 1, t - 1, 1, 1)
    pair_cubes = [(gamma + nu * affine_relation[i] * affine_relation[j]) % prime
                  for i, j in combinations(range(4), 2)]
    return positions, modes, pair_cubes, 4*gamma % prime


def collinear_residue(prime, s):
    def inverse(value):
        return pow(value % prime, -1, prime)

    positions = tuple((x, 0) for x in (-1, -s, s, 1))
    modes = tuple(tuple((x, 0) for x in values) for values in ((s, -1, 1, -s), (1, -1, -1, 1)))
    pair_cubes = [inverse(delta)**3 % prime for delta in (1-s, 1+s, 2, 2*s, 1+s, 1-s)]
    lam = (inverse(1-s)**2 + inverse(1+s)**2 + inverse(4)) % prime
    return positions, modes, pair_cubes, lam


def modular_velocity_equations(prime, positions, modes, pair_cubes, lam):
    """Generate both sides of I^(n)=2 U^(n-2) over the residue field."""
    context = nmod_mpoly_ctx.get(tuple(map(str, SHAPE)) + ("w",), modulus=prime)
    a, b, c, d, w = context.gens()

    def const(value):
        return context.constant(int(value) % prime)

    def inverse(value):
        return pow(int(value) % prime, -1, prime)

    def dot(first, second):
        return sum(x * y for x, y in zip(first, second, strict=True))

    positions = tuple(tuple(map(const, vector)) for vector in positions)
    shape_velocities = tuple((a*x + b*y - c*u - d*v, a*u + b*v + c*x + d*y)
                             for (x, u), (y, v) in zip(*modes, strict=True))
    kinetic = const(0)
    size = const(0)
    position_series = []
    for (x, y), (vx, vy) in zip(positions, shape_velocities, strict=True):
        velocity = (vx - w * y, vy + w * x)
        position_series.append([(x, y), velocity])
        kinetic += dot(velocity, velocity)
        size += x*x + y*y
    for vectors in (positions, shape_velocities):
        require(all(not sum(components) for components in zip(*vectors, strict=True)),
                "The reduction left the center of mass frame")
    require(not sum(dot(q, v) for q, v in zip(positions, shape_velocities, strict=True))
            and not sum(dot((-y, x), velocity) for (x, y), velocity
                        in zip(positions, shape_velocities, strict=True)),
            "The shape velocities must be orthogonal to scale and rotation")
    energy_ratio = kinetic * inverse((size * lam).coeffs()[0])
    half = inverse(2)
    pairs = {pair: ([], [], cube) for pair, cube in zip(combinations(range(4), 2), pair_cubes, strict=True)}
    generators = []
    for k in range(ORDER - 1):
        acceleration = [[const(0), const(0)] for _ in positions]
        potential = const(0)
        for (i, j), (squared, inverse_cube, leading) in pairs.items():
            separation = [tuple(x-y for x, y in zip(p, q, strict=True)) for p, q in
                          zip(position_series[i][:k+1], position_series[j][:k+1], strict=True)]
            squared.append(sum(dot(separation[s], separation[k-s]) for s in range(k+1)))
            if k == 0:
                require(squared[0]**3 * leading**2 == const(1), "A pair force has the wrong magnitude")
                inverse_cube.append(const(leading))
            else:
                scale = inverse(k) * inverse(squared[0].coeffs()[0])
                inverse_cube.append(-scale * sum((half*s + k) * squared[s] * inverse_cube[k-s]
                                                 for s in range(1, k+1)))
            potential += sum(squared[s] * inverse_cube[k-s] for s in range(k+1))
            for axis in range(2):
                force = sum(separation[s][axis] * inverse_cube[k-s] for s in range(k+1))
                acceleration[i][axis] -= force
                acceleration[j][axis] += force
        for i, body in enumerate(position_series):
            if k == 0:
                require(all(acc + lam*q == const(0) for acc, q in
                            zip(acceleration[i], positions[i], strict=True)),
                        "The reduced geometry is not central")
            body.append(tuple(acc * inverse((k+1) * (k+2)) for acc in acceleration[i]))
        inertia = sum(dot(body[s], body[k+2-s]) for body in position_series for s in range(k+3))
        if k == 0:
            require(potential == size * lam and inertia == kinetic - potential,
                    "The second inertia derivative does not match the energy constraint")
        else:
            require((k+1) * (k+2) * inertia == 2 * potential,
                    "The two modular inertia calculations disagree")
        if k == 1:
            require(not potential, "The third derivative must vanish on the reduced velocity space")
        if k < 2:
            continue

        grouped_terms = [{} for _ in range(k//2 + 1)]
        for powers, coefficient in potential.terms():
            missing_degree = k - sum(powers)
            require(missing_degree >= 0 and missing_degree % 2 == 0,
                    "A Taylor coefficient has the wrong velocity degree or parity")
            grouped_terms[missing_degree//2][powers] = coefficient
        homogeneous = sum(context.from_dict(terms) * energy_ratio**power
                          for power, terms in enumerate(grouped_terms))
        require(all(sum(powers[:-1]) >= 2 for powers, _ in homogeneous.terms()),
                "A homogeneous generator has a term of shape degree below two")
        # All terms have total degree k. Recover their w powers by homogenizing.
        generators.append((sp.Poly.from_dict({powers[:-1]: int(value)
                                             for powers, value in homogeneous.terms()}, SHAPE), k))
    return generators


def rank_certificate(geometry, prime, generators, quotient_bound):
    """Certify the exact characteristic-zero Macaulay span via upper/lower rank trapping.

    In characteristic zero over the configuration field `K`, every generator has
    shape degree `>= 2`, so every column of the homogeneous degree-`DEGREE`
    Macaulay matrix `M_0` vanishes on the `1 + 4 = 5` rows of shape degree `<= 1`
    (`w^11` and `{a, b, c, d} w^10`) and projects into a subspace of dimension at
    most `15 - quotient_bound` on the `10` quadratic-shape rows (`shape^2 w^9`).
    Hence `colspan_K(M_0)` lies inside a subspace `W_allowed` of dimension at most
    `rows - quotient_bound` containing every monomial of shape degree `>= 3`
    (in particular `a^11, b^11, c^11, d^11`). Because specialization modulo `prime`
    cannot increase matrix rank (`rank_K(M_0) >= rank_Fp(M_p)`), verifying
    `rank_Fp(M_p) == rows - quotient_bound` traps
    `dim_K(colspan_K(M_0)) == dim_K(W_allowed) == rows - quotient_bound`,
    forcing `colspan_K(M_0) == W_allowed` and placing `a^11, b^11, c^11, d^11` in
    the homogeneous ideal over `K` (so `a = b = c = d = 0` for all real velocities).
    """
    matrix = macaulay_matrix(generators, SHAPE, DEGREE, prime)
    rows, columns = map(int, matrix.shape)
    row_monomials = homogeneous_monomials(DEGREE, len(SHAPE) + 1)
    require(rows == len(row_monomials) == comb(DEGREE + len(SHAPE), len(SHAPE)),
            "Unexpected homogeneous row count")
    # Verify explicitly that all shape-degree <= 1 rows are identically zero.
    for row_idx, powers in enumerate(row_monomials):
        if sum(powers[:-1]) <= 1:
            require(not matrix[row_idx].any(), "Generator leaked into shape degree <= 1")
    rank = nmod_mat(matrix.tolist(), prime).rank()
    require(rank == rows - quotient_bound, "The residue rank does not certify the required span")
    # Verify explicitly that all pure shape powers a^11, b^11, c^11, d^11 lie in colspan(M_p).
    pure_indices = [
        row_monomials.index(tuple(DEGREE if i == axis else 0 for i in range(len(SHAPE) + 1)))
        for axis in range(len(SHAPE))
    ]
    augmented = [
        row + [1 if r_idx == p_idx else 0 for p_idx in pure_indices]
        for r_idx, row in enumerate(matrix.tolist())
    ]
    require(nmod_mat(augmented, prime).rank() == rank,
            "Pure shape powers a^11..d^11 are not in the certified Macaulay column span")
    profile = []
    for stop in range(1, len(generators)):
        prior = macaulay_matrix(generators[:stop], SHAPE, DEGREE, prime)
        profile.append({"order": generators[stop-1][1] + 2,
                        "quotient_dimension": rows - nmod_mat(prior.tolist(), prime).rank()})
    profile.append({"order": ORDER, "quotient_dimension": rows - rank})
    return {
        "geometry": geometry,
        "inertia_derivative_order": ORDER,
        "homogeneous_degree": DEGREE,
        "matrix_shape": [rows, columns],
        "matrix_rank_mod_prime": rank,
        "characteristic_zero_quotient_lower_bound": quotient_bound,
        "residue_quotient_dimension_by_order": profile,
        "disposition": "Rigid rotation follows from the characteristic-zero span and the second derivative",
    }


def certify():
    isosceles = modular_velocity_equations(ISOSCELES_PRIME, *isosceles_residue(ISOSCELES_PRIME, *ISOSCELES_RESIDUE))
    collinear = modular_velocity_equations(COLLINEAR_PRIME, *collinear_residue(COLLINEAR_PRIME, COLLINEAR_RESIDUE))
    # At the isosceles configuration only six generators contribute to the
    # ten dimensional quadratic part. Multiplication by w is the only way a
    # coefficient of shape degree two can contribute to this part.
    isosceles_bound = 1 + len(SHAPE) + len(homogeneous_monomials(2, len(SHAPE))) - len(isosceles)
    # In the collinear basis (a,c) are even and (b,d) are odd under central
    # inversion accompanied by reversal of the labels. Reflection in the line
    # changes (c,d,w) to (-c,-d,-w), leaving only ac and bd in the odd quadratic
    # jets. The three even orders contribute at most three further quadratics.
    require(all((powers[1] + powers[3]) % 2 == (degree - powers[0] - powers[1]) % 2 == 0
                for polynomial, degree in collinear for powers, _ in polynomial.terms()),
            "The collinear symmetries do not verify")
    even_orders = sum(degree % 2 == 0 for _, degree in collinear)
    collinear_bound = 1 + len(SHAPE) + len(homogeneous_monomials(2, len(SHAPE))) - even_orders - 2
    return {
        "schema": 1,
        "scope": "All centered real planar velocities at the equal-mass isosceles and collinear central configurations",
        "isosceles": rank_certificate(isosceles_geometry_certificate(), ISOSCELES_PRIME, isosceles,
                                      isosceles_bound),
        "collinear": rank_certificate(collinear_geometry_certificate(), COLLINEAR_PRIME, collinear,
                                      collinear_bound),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=Path("central_equal_mass_certificate.json"))
    args = parser.parse_args()
    certificate = certify()
    args.output.write_text(json.dumps(certificate, indent=2) + "\n")
    print(f"Rigid rotation through inertia derivative {ORDER}. Saved {args.output}")


if __name__ == "__main__":
    main()
