"""Check the exact conjugate-shape constraints for a collinear star resonance.

The mass vector is the cross product of the centrality row and the
row fixing the ratio of the two force eigenvalues. Compute the conditions
that this mass vector and the scale-invariant potential agree at two
distinct position ratios. The two roots of the resonance polynomial
are conjugate over Q, so one exact quadratic field calculation checks both.
"""

from math import comb

import sympy as sp

from rectangle_pilot import require


T, A, B = sp.symbols("t A B")
DISCRIMINANT_ROOT = sp.sqrt(2089)
FIELD = sp.QQ.algebraic_field(DISCRIMINANT_ROOT)
RESONANCE = (17+DISCRIMINANT_ROOT)/64


def mass_polynomials(outer_sign):
    """Recover the projective masses from the two linear force identities."""
    p, q, r = 1, 1/T**3, outer_sign/(1+T)**3
    first_gap = sp.Matrix([p, p, (1+T)*r-T*q])
    second_gap = sp.Matrix([(1+1/T)*r-p/T, q, q])
    trace = sp.Matrix([p+r, p+q, q+r])
    vector = (first_gap-second_gap).cross(trace-(1+RESONANCE)*first_gap)
    masses = tuple(sp.Poly(sp.cancel(component*T**5*(1+T)**4), T, domain=FIELD)
                   for component in vector)
    common = masses[0].gcd(masses[1]).gcd(masses[2])
    expected = 1 if outer_sign == 1 else (T*T+T+1)**2
    require(common.monic() == sp.Poly(expected, T, domain=FIELD),
            "All rank-one shapes of the centrality and trace rows are known")
    return tuple(component.exquo(common) for component in masses)


def potential_fraction(masses, outer_sign):
    """Return the numerator and denominator of U^2 I at mass sum one."""
    m1, m2, m3 = masses
    total = m1+m2+m3
    t = sp.Poly(T, T, domain=FIELD)
    potential = m1*m2*t*(1+t)+m2*m3*(1+t)+outer_sign*m1*m3*t
    inertia = m1*m2+m2*m3*t*t+m1*m3*(1+t)**2
    numerator = potential**2*inertia
    denominator = t*t*(1+t)**2*total**6
    common = numerator.gcd(denominator)
    return numerator.exquo(common), denominator.exquo(common)


def symmetric_difference(first, second):
    """Express [f(t)g(u)-f(u)g(t)]/(t-u) in A=t+u and B=tu."""
    f, g = first.rep.to_dict(), second.rep.to_dict()
    coefficients = {}
    degree = max(first.degree(), second.degree())
    for i in range(degree+1):
        for j in range(i):
            coefficient = f.get((i,), FIELD.zero)*g.get((j,), FIELD.zero)
            coefficient -= f.get((j,), FIELD.zero)*g.get((i,), FIELD.zero)
            if not coefficient:
                continue
            difference = i-j-1
            for lower in range(difference//2+1):
                powers = (difference-2*lower, j+lower)
                value = (-1)**lower*comb(difference-lower, lower)*coefficient
                coefficients[powers] = coefficients.get(powers, FIELD.zero)+value
    return sp.Poly.from_dict(coefficients, (A, B), domain=FIELD).as_expr()


def verify_conjugate_shapes():
    d = -2/RESONANCE
    targets = {
        1: (B**2*(B-1),),
        -1: ((A+1)*(B-1)*(B-d), (B-d)*(A-d*B**2+B+1), (A+1)*(A+2*B-d)),
    }
    for outer_sign in (1, -1):
        masses = mass_polynomials(outer_sign)
        mass_constraints = [symmetric_difference(mass, masses[2]) for mass in masses[:2]]
        mass_basis = sp.groebner(mass_constraints, A, B, domain=FIELD, order="grevlex")
        potential = symmetric_difference(*potential_fraction(masses, outer_sign))
        potential_remainder = mass_basis.reduce(potential)[1]
        basis = sp.groebner([*mass_basis, potential_remainder], A, B, domain=FIELD, order="grevlex")
        for target in targets[outer_sign]:
            require(basis.reduce(sp.expand(target))[1] == 0,
                    f"Conjugate-shape elimination for outer sign {outer_sign}")
    print("Verified the conjugate-shape polynomials for both signed collinear resonances.")


def verify_cyclic_collinear_reality():
    """Factor the reality condition for the full cyclic signed branch."""
    quadratic = T*T-A*T+B
    q, r = 1/T**3, -1/(1+T)**3
    first_gap = sp.Matrix([1, 1, (1+T)*r-T*q])
    second_gap = sp.Matrix([(1+1/T)*r-1/T, q, q])
    cubic = (first_gap-second_gap).applyfunc(
        lambda value: sp.cancel(value*T**3*(1+T)**2/(T*T+T+1)))
    coefficients = [sp.Poly(sp.rem(value, quadratic, T), T) for value in cubic]
    mass_constant = sp.Matrix([value.nth(0) for value in coefficients])
    mass_linear = sp.Matrix([value.nth(1) for value in coefficients])
    m1, m2, m3 = (sp.expand(value) for value in mass_constant.cross(mass_linear))
    rank_loss = sp.groebner([m1, m2, m3], A, B)
    require(list(rank_loss) == [A+1, B-1], "The only cyclic rank loss has equal inverse cubes")

    potential = sp.rem(m1*m2*T*(1+T)+m2*m3*(1+T)-m1*m3*T, quadratic, T)
    inertia = sp.rem(m1*m2+m2*m3*T*T+m1*m3*(1+T)**2, quadratic, T)
    numerator = sp.Poly(sp.rem(sp.rem(potential**2, quadratic, T)*inertia, quadratic, T), T)
    denominator = sp.Poly(sp.rem(T*T*(1+T)**2, quadratic, T), T)
    reality = numerator.nth(1)*denominator.nth(0)-numerator.nth(0)*denominator.nth(1)
    factors = -m1*m2*m3*B*(A+1)*(A+B)*(A*A-4*B)*(B-1)*(A+B+1)*(A+2*B+2)**3
    require(sp.expand(reality-factors) == 0, "Factorization of the cyclic collinear reality condition")
    print("Verified the reality factorization for every cyclic signed collinear limit.")


if __name__ == "__main__":
    verify_conjugate_shapes()
    verify_cyclic_collinear_reality()
