"""Exclude ordered equal-mass configurations (0,1,2,2+s), s>0, at a rate extremum.

Use the first seven inertia derivatives and zero acceleration of the
selected squared distance. Certify every shape parameter by exact
determinants and modular rank checks at their irreducible factors.
Run with requirements-audit.txt.
"""

from functools import reduce
from itertools import combinations
from math import lcm

from flint import fmpz_mat, fmpz_poly, nmod_poly
import numpy as np
import sympy as sp
from sympy.polys.domains import QQ
from sympy.polys.rings import ring

from macaulay_certificate import homogeneous_monomials, modular_row_rank
from rectangle_pilot import require
from taylor_dynamics import collinear_potential_forms, position_taylor_coefficients, potential_coefficients


FIELD = QQ.frac_field("s")
S, = FIELD.gens
RING, C, Y1, Y2, Y3 = ring("c,u,v,w", FIELD)
S_SYMBOL, C_SYMBOL, U_SYMBOL, V_SYMBOL, W_SYMBOL = sp.symbols("s c u v w")
POSITIONS = (FIELD.zero, FIELD.one, FIELD(2), 2+S)
PAIRS = tuple(combinations(range(4), 2))

# Irreducible factor degree, prime, residue shape, full row minor.
FIBERS = (
    ((272, 107, 39, 28), (27, 101, 92, 57)),
    ((273, 101, 75, 50), (28, 107, 14, 53)),
    ((262, 101, 9, 10), (27, 101, 18, 29)),
    ((273, 103, 69, 53), (28, 139, 110, 81)),
    ((252, 101, 9, 36), (26, 101, 94, 54)),
    ((261, 101, 12, 79), (26, 101, 77, 32)),
)
DETERMINANT_DEGREES = (797, 797, 810, 797, 797, 810)


def axial_basis(forces, allowed):
    """Clear the axial kernel cofactors and verify they span for all positive gaps."""
    equations = sp.Matrix([[1]*4, [x.as_expr() for x in POSITIONS], [a.as_expr() for a in forces]])
    raw = [FIELD((-1)**i*equations[:, [j for j in range(4) if i != j]].det()) for i in range(4)]
    denominator = reduce(lambda left, right: left.lcm(right), (value.denom for value in raw))
    check_denominator(denominator, allowed)
    basis = [value*FIELD(denominator) for value in raw]
    common = reduce(lambda left, right: left.gcd(right), (value.numer for value in basis))
    require(common.degree() == 0, "The axial basis could vanish at an interior shape")
    return tuple(value*FIELD(1)/FIELD(common) for value in basis)


def check_denominator(denominator, allowed):
    factors = sp.Poly(denominator.as_expr(), S_SYMBOL, domain=QQ).sqf_part()
    require(allowed.rem(factors).is_zero, "Unclassified shape denominator")


def reduce_form(form, degree, odd, axial_squared, allowed):
    """Divide by the nonzero axial coordinate if odd, then substitute its square."""
    result = RING.zero
    for (a, b, d, e), coefficient in form.items():
        require(a >= odd and (a-odd) % 2 == 0, "Unexpected axial parity")
        result += coefficient*axial_squared**((a-odd)//2)*Y1**b*Y2**d*Y3**e
    denominator = reduce(lambda left, right: left.lcm(right),
                         (coefficient.denom for coefficient in result.values()))
    check_denominator(denominator, allowed)
    terms = {}
    for powers, coefficient in (result*FIELD(denominator)).items():
        require(not powers[0] and sum(powers) == degree, "The transverse form must be homogeneous")
        terms[powers[1:]] = sp.Poly(coefficient.as_expr(), S_SYMBOL, domain=QQ)
    return terms


def multiplication_columns(forms, degree):
    """Monomial multiples with univariate polynomials as matrix entries."""
    rows = homogeneous_monomials(degree, 3)
    row_index = {powers: i for i, powers in enumerate(rows)}
    columns = []
    for terms, generator_degree in forms:
        for multiplier in homogeneous_monomials(degree-generator_degree, 3):
            columns.append({row_index[tuple(a+b for a, b in zip(powers, multiplier, strict=True))]: coefficient
                            for powers, coefficient in terms.items()})
    return len(rows), columns


def modular_matrix(columns, row_count, prime, parameter):
    matrix = np.zeros((row_count, len(columns)), dtype=np.int64)
    values = {}
    for j, column in enumerate(columns):
        for i, polynomial in column.items():
            if polynomial not in values:
                coefficients = [int(c.p)*pow(int(c.q), -1, prime) % prime
                                for c in reversed(polynomial.all_coeffs())]
                values[polynomial] = int(nmod_poly(coefficients, prime)(parameter))
            matrix[i, j] = values[polynomial]
    return matrix


def select_minor(columns, row_count):
    for prime in (101, 103):
        for parameter in (2, 3, 4, 5):
            try:
                numeric = modular_matrix(columns, row_count, prime, parameter)
            except ValueError:
                continue
            rank, pivots, _ = modular_row_rank(numeric, prime)
            if rank == row_count:
                return [columns[index] for index in pivots]
    raise ArithmeticError("No full minor found at the rational samples")


def integer_columns(columns):
    """Clear rational scalars and set aside polynomial column contents."""
    primitive = []
    content = fmpz_poly([1])
    for column in columns:
        denominator = lcm(*(int(c.q) for poly in column.values() for c in poly.all_coeffs()))
        integer = {row: fmpz_poly([int(c*denominator) for c in reversed(poly.all_coeffs())])
                   for row, poly in column.items()}
        factor = reduce(lambda left, right: left.gcd(right), integer.values())
        content *= factor
        primitive.append({row: poly//factor for row, poly in integer.items()})
    return primitive, content


def determinant(columns):
    """Interpolate the integer determinant at enough consecutive integer points."""
    columns, content = integer_columns(columns)
    dimension = len(columns)
    bound = sum(max(value.degree() for value in column.values()) for column in columns)
    unique = tuple(dict.fromkeys(tuple(poly.coeffs()) for column in columns for poly in column.values()))
    indices = {poly: i for i, poly in enumerate(unique)}
    grid = [indices[tuple(column[row].coeffs())] if row in column else len(unique)
            for row in range(dimension) for column in columns]
    polynomials = [fmpz_poly(list(coefficients)) for coefficients in unique]

    def at(parameter):
        values = [poly(parameter) for poly in polynomials]+[0]
        return fmpz_mat(dimension, dimension, [values[i] for i in grid]).det()

    differences = [at(parameter) for parameter in range(bound+1)]
    result, falling, factorial = fmpz_poly(), fmpz_poly([1]), 1
    for degree in range(bound+1):
        coefficient, remainder = divmod(differences[0], factorial)
        require(remainder == 0, "An integer determinant has nonintegral Newton coefficients")
        result += coefficient*falling
        differences = [right-left for left, right in zip(differences, differences[1:])]
        falling *= fmpz_poly([-degree, 1])
        factorial *= degree+1
    require(result(bound+1) == at(bound+1), "Determinant failed its extra interpolation check")
    return result*content


def verify_factors(polynomial, safe, generators, witnesses):
    row_count, columns = multiplication_columns(generators, 6)
    checked = set()
    residues = {record[0]: record[1:] for record in witnesses}
    for factor, _ in polynomial.factor()[1]:
        if not safe % factor:
            continue
        degree = factor.degree()
        require(degree in residues and degree not in checked, "An exceptional determinant factor is unclassified")
        prime, root, expected = residues[degree]
        reduced = nmod_poly([int(value) % prime for value in factor.coeffs()], prime)
        require(reduced and reduced(root) == 0, "The modular fiber is not on the factor")
        rank, _, minor = modular_row_rank(modular_matrix(columns, row_count, prime, root), prime)
        require(rank == row_count and minor == expected, "The modular fiber did not verify full rank")
        checked.add(degree)
    require(checked == set(residues), "The expected factors did not replay")


def check_taylor(velocities, gravity, forms):
    values = {S_SYMBOL: 2, C_SYMBOL: 1, U_SYMBOL: sp.Rational(2, 3),
              V_SYMBOL: -sp.Rational(1, 2), W_SYMBOL: sp.Rational(1, 5)}
    points = [(point.as_expr().subs(values), 0) for point in POSITIONS]
    speeds = [tuple(component.as_expr().subs(values) for component in velocity)
              for velocity in velocities]
    effective_mass = gravity.as_expr().subs(values)
    check = position_taylor_coefficients([effective_mass]*4, points, speeds, 5)
    expected = potential_coefficients([1]*4, check, 5)
    require(all(form.as_expr().subs(values) == expected[n] for n, form in forms.items()),
            "The symbolic collinear jets disagree with the independent Cartesian jets")


def main():
    forces = [sum((POSITIONS[j]-x)/(POSITIONS[max(i, j)]-POSITIONS[min(i, j)])**3
                  for j in range(4) if j != i) for i, x in enumerate(POSITIONS)]
    potential = sum(1/(POSITIONS[j]-POSITIONS[i]) for i, j in PAIRS)
    collision_factors = S_SYMBOL*(S_SYMBOL+1)*(S_SYMBOL+2)
    axial = tuple(C*value for value in axial_basis(forces, sp.Poly(collision_factors, S_SYMBOL)))
    transverse = (Y1, Y2, Y3, -Y1-Y2-Y3)
    velocities = tuple(zip(axial, transverse, strict=True))
    gravity = sum(x*x+y*y for x, y in velocities)/potential
    forms = collinear_potential_forms(RING, POSITIONS, velocities, gravity, 5)
    check_taylor(velocities, gravity, forms)
    coefficient = forms[2][(2, 0, 0, 0)]
    axial_squared = (C*C*coefficient-forms[2])/coefficient
    allowed = sp.Poly(collision_factors*potential.numer.as_expr()*coefficient.numer.as_expr(), S_SYMBOL).sqf_part()
    safe = fmpz_poly([int(value) for value in reversed(allowed.clear_denoms()[1].all_coeffs())])
    higher = [(reduce_form(forms[n], n-n%2, n%2, axial_squared, allowed), n-n%2) for n in (3, 4, 5)]
    for (i, j), expected_degree, witnesses in zip(PAIRS, DETERMINANT_DEGREES, FIBERS, strict=True):
        radial_force = (POSITIONS[i]-POSITIONS[j])*(forces[i]-forces[j])
        acceleration = (axial[i]-axial[j])**2+(transverse[i]-transverse[j])**2+gravity*radial_force
        generators = [(reduce_form(acceleration, 2, 0, axial_squared, allowed), 2), *higher]
        rows, columns = multiplication_columns(generators, 5)
        require((rows, len(columns)) == (21, 26), "Unexpected collinear matrix size")
        polynomial = determinant(select_minor(columns, rows))
        require(polynomial.degree() == expected_degree, "Unexpected determinant degree")
        verify_factors(polynomial, safe, generators, witnesses)
        print(f"Reference pair {i+1}{j+1}: degree {expected_degree}, verified both exceptional factors", flush=True)


if __name__ == "__main__":
    main()
