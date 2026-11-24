"""Check inertia coefficients at a star with an equilateral equal-mass triple.

Construct the centered Newton series over the cube-root field through
order nine. Orders three and six determine the leading exterior square
and the exterior mass. At those values order nine is nonzero.
"""

from itertools import combinations

import sympy as sp
from sympy.polys.fields import field

from rectangle_pilot import require


ROOT = (-1+sp.sqrt(3)*sp.I)/2
BASE = sp.QQ.algebraic_field(ROOT)
FIELD, MU, G, OFFSET = field("mu,g,offset", BASE)
ZERO, ONE = FIELD.zero, FIELD.one
OMEGA = FIELD.ground_new(BASE.from_sympy(ROOT))
PHASES = (ONE, OMEGA, OMEGA**2)
TIME_SQUARE = -ONE/4


def product_coefficient(left, right, order):
    return sum(left[j]*right[order-j] for j in range(order+1))


def inverse_cube(squares):
    """Return the Taylor series of S**(-3/2) for S(0)=1."""
    require(not (squares[0]-ONE).numer, "The normalized squared distance has constant term one")
    coefficients = [ONE]
    for j in range(1, len(squares)):
        derivative = sum((2*j+k)*squares[k]*coefficients[j-k] for k in range(1, j+1))
        coefficients.append(-derivative/(2*j))
    return coefficients


def internal_forces(plus, minus, order):
    forces = [[ZERO, ZERO] for _ in PHASES]
    for i, j in combinations(range(3), 2):
        differences = tuple([positions[j][k]-positions[i][k] for k in range(order+1)]
                            for positions in (plus, minus))
        squares = [product_coefficient(*differences, k)/3 for k in range(order+1)]
        cubes = inverse_cube(squares)
        for axis, difference in enumerate(differences):
            force = product_coefficient(difference, cubes, order)/3
            forces[i][axis] += force
            forces[j][axis] -= force
    return forces


def external_forces(plus, minus, w_plus, w_minus, mass, strength, order):
    relative = [[ZERO, ZERO] for _ in PHASES]
    outer = [ZERO, ZERO]
    for i, phase in enumerate(PHASES):
        first = [plus[i][j]-(w_plus[j-2] if j >= 2 else ZERO) for j in range(order)]
        second = [(minus[i][j-2] if j >= 2 else ZERO)-w_minus[j] for j in range(order)]
        squares = [-product_coefficient(first, second, j)*phase**2 for j in range(order)]
        cubes = inverse_cube(squares)
        relative[i][1] = -strength*product_coefficient(second, cubes, order-1)
        outer[0] += strength*product_coefficient(first, cubes, order-1)/mass
        if order >= 3:
            relative[i][0] = -strength*product_coefficient(first, cubes, order-3)
            outer[1] += strength*product_coefficient(second, cubes, order-3)/mass
    mean = tuple(sum(force[axis] for force in relative)/3 for axis in range(2))
    centered = [[force[axis]-mean[axis] for axis in range(2)] for force in relative]
    return centered, outer


def solve_small_system(matrix, force):
    if len(force) == 1:
        return (force[0]/matrix[0][0],)
    a, b = matrix[0]
    c, d = matrix[1]
    determinant = a*d-b*c
    return ((d*force[0]-b*force[1])/determinant,
            (a*force[1]-c*force[0])/determinant)


def inertia_series(max_order, mass, strength, offset):
    plus, minus = [[phase] for phase in PHASES], [[phase**2] for phase in PHASES]
    w_plus, w_minus = [offset], [ONE]
    inertia = {}
    for order in range(1, max_order+1):
        for body in plus+minus:
            body.append(ZERO)
        w_plus.append(ZERO)
        w_minus.append(ZERO)
        exterior, outer = external_forces(plus, minus, w_plus, w_minus, mass, strength, order)
        internal = internal_forces(plus, minus, order)
        if order == 2:
            require(all(value == ZERO for force in exterior+internal for value in force)
                    and outer == [ZERO, ZERO], "There is no force at the free radial frequency")
        else:
            powers = ((order+1) % 3, (order-1) % 3)
            axes = tuple(axis for axis, power in enumerate(powers) if power)
            phases = tuple(tuple(phase**power for phase in PHASES) for power in powers)
            matrix = [[ZERO for _ in axes] for _ in axes]
            for column, axis in enumerate(axes):
                bodies = (plus, minus)[axis]
                for body, phase in zip(bodies, phases[axis], strict=True):
                    body[order] = phase
                perturbed = internal_forces(plus, minus, order)
                for row, component in enumerate(axes):
                    rate = TIME_SQUARE*(order+(-2, 2)[component])**2 if component == axis else ZERO
                    matrix[row][column] = rate-(perturbed[0][component]-internal[0][component])
                for body in bodies:
                    body[order] = ZERO

            force = [internal[0][axis]+exterior[0][axis] for axis in axes]
            for axis, value in zip(axes, solve_small_system(matrix, force), strict=True):
                for body, phase in zip((plus, minus)[axis], phases[axis], strict=True):
                    body[order] = value*phase

        w_plus[order], w_minus[order] = (force/(TIME_SQUARE*order**2) for force in outer)
        triangle = sum(product_coefficient(x, y, order) for x, y in zip(plus, minus, strict=True))
        inertia[order] = triangle+mass*product_coefficient(w_plus, w_minus, order)
    return inertia


def verify_equal_inner_star():
    third = inertia_series(3, MU, G, OFFSET)
    require(not (third[3]-4*G*(15+7*OFFSET)/15).numer, "Inertia fixes the leading exterior square")
    sixth = inertia_series(6, MU, G, -15*ONE/7)
    require(not (sixth[6]-G**2*(87*MU-77)/(147*MU)).numer, "Inertia fixes the exterior reduced mass")
    mass = 77*ONE/87
    strength = -(1+2*OMEGA)*231/184
    ninth = inertia_series(9, mass, strength, -15*ONE/7)
    require(all(ninth[j] == ZERO for j in range(1, 9)), "The lower inertia coefficients vanish")
    require(not (ninth[9]+71311805*(1+2*OMEGA)/100158744).numer, "The ninth inertia coefficient is nonzero")
    print("Verified the third, sixth and ninth inertia coefficients at every equal-inner-mass star.")


if __name__ == "__main__":
    verify_equal_inner_star()
