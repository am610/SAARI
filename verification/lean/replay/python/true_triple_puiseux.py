"""Exclude a finite complex true triple coincidence for four equal masses.

Construct the signed Newtonian position series in tau = t**(1/3) over
Q(omega), where omega is a primitive cube root of unity. Verify exact
univariate Bezout identities after the forced inertia coefficients have
split the four sign patterns of the exterior distances into branches.
"""

from itertools import combinations

import sympy as sp
from sympy.polys.domains import QQ
from sympy.polys.rings import ring

from rectangle_pilot import require


OMEGA = (-1 + sp.sqrt(3)*sp.I)/2
FIELD = QQ.algebraic_field(OMEGA)
RING, Y, X, P, Q, SPIN = ring("y,x,p,q,o", FIELD)
ROOT = RING(FIELD.from_sympy(OMEGA))
IMAGINARY = 2*ROOT + 1
UNIT = Y**2 + X**2 - 1
ZERO_VECTOR = (RING.zero, RING.zero)
MASS = QQ(2, 27)


def reduce_unit(value):
    return RING(value).rem(UNIT)


def difference(left, right):
    return left[0]-right[0], left[1]-right[1]


def dot(left, right):
    return left[0]*right[0] + left[1]*right[1]


def force_coefficient(separation, initial_square, initial_inverse_cube, order):
    """Return one coefficient of separation times the signed inverse cube."""
    squares = [RING(initial_square)]
    cubes = [RING(initial_inverse_cube)]
    for degree in range(1, order+1):
        squares.append(reduce_unit(sum(dot(separation[j], separation[degree-j]) for j in range(degree+1))))
        numerator = -sum((2*degree+j)*squares[j]*cubes[degree-j] for j in range(1, degree+1))
        cubes.append(reduce_unit(numerator/(2*degree*initial_square)))
    return tuple(reduce_unit(sum(separation[j][axis]*cubes[order-j] for j in range(order+1)))
                 for axis in range(2))


def centered_series(signs, order, free_parallel=(P, Q)):
    """Compute the centered positions and inertia from the rescaled Newton equations."""
    phases = (RING.one, ROOT, ROOT**2)
    cluster = [[ZERO_VECTOR, ZERO_VECTOR, (phase/(ROOT-1), RING.zero)] for phase in phases]
    exterior = [(X, Y), ZERO_VECTOR, ZERO_VECTOR, (-SPIN*Y, SPIN*X)]
    coefficients = {}
    tangent_eigenvalue = QQ(4, 9)
    normal_eigenvalue = QQ(-2, 9)
    for degree in range(3, order+1):
        acceleration = QQ(degree*(degree-3), 9)
        if degree == 4:
            for body, phase in zip(cluster, phases, strict=True):
                body.append((free_parallel[0]*phase + free_parallel[1]*phase**2, RING.zero))
            exterior.append(ZERO_VECTOR)
            continue

        for body in cluster:
            body.append(ZERO_VECTOR)
        # The inner coefficient is for u/tau**2, with the unknown term set to zero.
        internal = [[RING.zero, RING.zero] for _ in cluster]
        for i, j in combinations(range(3), 2):
            separation = [difference(cluster[j][k], cluster[i][k]) for k in range(2, degree+1)]
            square = dot(separation[0], separation[0]).get((0,)*5)
            coefficient = force_coefficient(separation, square, 1, degree-2)
            for axis in range(2):
                internal[i][axis] += MASS*coefficient[axis]
                internal[j][axis] -= MASS*coefficient[axis]

        external = [ZERO_VECTOR]*3
        if degree >= 6:
            for i, sign in enumerate(signs):
                separation = [difference(exterior[k], cluster[i][k]) for k in range(degree-5)]
                external[i] = force_coefficient(separation, 1, sign, degree-6)
        average = tuple(sum(force[axis] for force in external)/3 for axis in range(2))
        for i, body in enumerate(cluster):
            force = tuple(internal[i][axis]+MASS*(external[i][axis]-average[axis]) for axis in range(2))
            body[degree] = (reduce_unit(force[0]/(acceleration-tangent_eigenvalue)),
                            reduce_unit(force[1]/(acceleration-normal_eigenvalue)))
        if degree >= 4:
            exterior.append(tuple(reduce_unit(-4*MASS*value/acceleration) for value in average))
            internal_inertia = sum(dot(body[k], body[degree-k]) for body in cluster for k in range(degree+1))
            exterior_inertia = sum(dot(exterior[k], exterior[degree-k]) for k in range(degree+1))
            coefficients[degree] = reduce_unit(MASS*internal_inertia+(3*MASS/4)*exterior_inertia)
    return cluster, exterior, coefficients


def inertia_series(signs, order, free_parallel=(P, Q)):
    """Compute the inertia coefficients from the centered, rescaled Newton equations."""
    return centered_series(signs, order, free_parallel)[2]


def require_coprime(rows, variable, label, extension=False):
    """Check a univariate Bezout identity over Q or Q(omega)."""
    def numerator(value):
        return sp.fraction(sp.together(value))[0]

    options = {"extension": OMEGA} if extension else {"domain": QQ}
    first, second = (sp.Poly(numerator(row), variable, **options) for row in rows)
    left, right, common = sp.gcdex(first, second)
    require(common.is_one and left*first+right*second == common, label)


def verify_first_coefficients(signs, coefficients):
    expected_six = -MASS*(-3*SPIN**2/4 + (3+IMAGINARY)*Q + RING(QQ(2*sum(signs), 27)))
    require(coefficients[6] == expected_six, "linear free-mode coefficient at order six")
    expected_eight = RING(QQ(4, 63))*P*Q
    if signs == (1, 1, -1):
        expected_eight -= 4*IMAGINARY*X/2835
        expected_eleven = 16*IMAGINARY*SPIN*Y/22275
    elif signs == (1, -1, -1):
        expected_eight -= 2*(3+IMAGINARY)*X/2835
        expected_eleven = 8*(3+IMAGINARY)*SPIN*Y/22275
    if abs(sum(signs)) == 1:
        require(coefficients[11] == expected_eleven, "mixed signs force zero spin or zero transverse offset")
    require(coefficients[8] == expected_eight, "free-mode product coefficient at order eight")


def verify_mixed(signs):
    coefficients = inertia_series(signs, 12)
    verify_first_coefficients(signs, coefficients)
    y, x, p, q, spin = RING.symbols
    # Q = 0 would force X = 0 and a nonzero spin by orders six and eight.
    # Order eleven would then give Y = 0, against X**2 + Y**2 = 1.
    q_value = sp.solve(coefficients[6].as_expr(), q)[0]
    p_value = sp.solve(coefficients[8].as_expr(), p)[0]
    rows = [coefficients[k].as_expr().subs(p, p_value).subs(q, q_value) for k in (10, 12)]
    require_coprime([row.subs(spin, 0) for row in rows], x, "mixed signs and zero spin", extension=True)
    for side in (1, -1):
        branch = {x: side, y: 0}
        require_coprime([row.subs(branch) for row in rows], spin,
                        "mixed signs and axial offset", extension=True)


def uniform_rational_form(value, offset, spin_squared):
    """Read the coefficient after X = (2*omega+1)*offset and SPIN**2 = spin_squared."""
    terms = {}
    imaginary = IMAGINARY.get((0,)*5)
    for (y, x, p, q, spin), coefficient in value.items():
        require(not (y or p or q or spin % 2), "unexpected variable after uniform reduction")
        rational = FIELD.to_sympy(coefficient*imaginary**x)
        require(rational.is_Rational, "uniform reduction must give rational coefficients")
        terms[x, spin//2] = rational
    return sp.Poly.from_dict(terms, (offset, spin_squared), domain=QQ).as_expr()


def verify_uniform(sign):
    signs = (sign,)*3
    zero_mode = inertia_series(signs, 15, (P, RING.zero))
    verify_first_coefficients(signs, inertia_series(signs, 8))
    spin_relation = SPIN**2 - RING(QQ(8*sign, 27))
    sixth = zero_mode[6].rem(spin_relation)
    require(not sixth, "uniform zero mode fixes the squared spin")
    twelfth = zero_mode[12].rem(spin_relation).exquo(X*(5*X**2-3))
    fifteenth = zero_mode[15].rem(spin_relation).exquo(SPIN*Y*(5*X**2-1))
    require(twelfth and twelfth.is_ground and fifteenth and fifteenth.is_ground,
            "uniform zero-mode factors")
    _, x, _, _, _ = RING.symbols
    require_coprime([x*(5*x**2-3), x**2-1], x, "uniform zero mode and axial offset")
    require_coprime([x*(5*x**2-3), 5*x**2-1], x, "uniform zero-mode contradiction")

    free_mode = (3*SPIN**2/4-RING(QQ(2*sign, 9)))/(3+IMAGINARY)
    coefficients = inertia_series(signs, 18, (RING.zero, free_mode))
    z, spin_squared = sp.symbols("z W")
    f12 = uniform_rational_form(coefficients[12], z, spin_squared)
    f15 = uniform_rational_form(coefficients[15].exquo(SPIN*Y*IMAGINARY), z, spin_squared)
    f18 = uniform_rational_form(coefficients[18], z, spin_squared)
    expected_fifteenth = 513*spin_squared*z-1575*z**2-152*sign*z-105
    scaling = sp.cancel(f15/expected_fifteenth)
    require(scaling.is_Rational and scaling.is_nonzero, "uniform order-fifteen equation")
    require_coprime([row.subs(spin_squared, 0) for row in (f12, f18)], z, "uniform signs and zero spin")
    for side in (1, -1):
        rows = [row.subs(z, side/(2*OMEGA+1)) for row in (f12, f18)]
        require_coprime(rows, spin_squared, "uniform signs and axial offset", extension=True)
    in_spin = sp.Poly(f15, spin_squared)
    spin_value = -in_spin.nth(0)/in_spin.nth(1)
    require_coprime([row.subs(spin_squared, spin_value) for row in (f12, f18)], z,
                    "uniform signs with nonzero spin and transverse offset")


if __name__ == "__main__":
    for signs in ((1, 1, -1), (1, -1, -1)):
        verify_mixed(signs)
        print(f"Verified mixed exterior signs {signs} through tau order 12.")
    for sign in (1, -1):
        verify_uniform(sign)
        print(f"Verified uniform exterior sign {sign:+d} through tau order 18.")
