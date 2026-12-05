"""Exact exclusion from a full row rank homogeneous Macaulay matrix.

A nonzero square minor modulo a prime is a nonzero integer minor. Full
row rank over the rationals implies that every monomial of the selected
degree is in the homogeneous ideal, excluding any projective common zero.
An affine unit ideal modulo a prime alone would not justify that lift.
"""

from functools import lru_cache
try:
    from math import comb
except ImportError:  # Python < 3.8 compatibility
    import sympy as _sp
    def comb(n, k):
        return int(_sp.binomial(n, k))

import numpy as np
import sympy as sp

from rectangle_pilot import require


@lru_cache(maxsize=None)
def homogeneous_monomials(degree, variables):
    if variables == 1:
        return ((degree,),)
    return tuple((first,) + tail for first in range(degree, -1, -1)
                 for tail in homogeneous_monomials(degree - first, variables - 1))


def macaulay_matrix(generators, variables, degree, prime):
    """Each generator is an integer Poly paired with a fixed homogenization degree."""
    if not sp.isprime(prime) or not 2 < prime < 1000000:
        raise ValueError("Use a prime between 2 and 1000000")
    if degree < 1:
        raise ValueError("The matrix degree must be positive")
    rows = homogeneous_monomials(degree, len(variables) + 1)
    require(len(rows) == comb(degree + len(variables), len(variables)), "Incorrect homogeneous row count")
    lookup = {monomial: index for index, monomial in enumerate(rows)}
    columns, terms = [], []
    for index, (polynomial, homogeneous_degree) in enumerate(generators):
        require(all(value.is_Integer for value in polynomial.coeffs()),
                "Clear rational coefficient denominators before building the integer matrix")
        require(polynomial.total_degree() <= homogeneous_degree,
                "The fixed homogenization degree is below the actual degree")
        terms.append([(powers + (homogeneous_degree - sum(powers),), int(value) % prime)
                      for powers, value in polynomial.terms()])
        if degree >= homogeneous_degree:
            columns.extend((index, multiplier) for multiplier in
                           homogeneous_monomials(degree - homogeneous_degree, len(variables) + 1))
    matrix = np.zeros((len(rows), len(columns)), dtype=np.int64)
    for column, (index, multiplier) in enumerate(columns):
        for powers, coefficient in terms[index]:
            monomial = tuple(first + second for first, second in zip(powers, multiplier))
            row = lookup[monomial]
            matrix[row, column] = (matrix[row, column] + coefficient) % prime
    return matrix


def modular_row_rank(matrix, prime):
    """Return rank, pivot columns, and the full row minor determinant if present."""
    values = np.asarray(matrix, dtype=np.int64).copy() % prime
    rows, columns = values.shape
    rank, pivots, determinant, swaps = 0, [], 1, 0
    for column in range(columns):
        candidates = np.flatnonzero(values[rank:, column])
        if not len(candidates):
            continue
        pivot = rank + int(candidates[0])
        if pivot != rank:
            values[[rank, pivot]] = values[[pivot, rank]]
            swaps += 1
        value = int(values[rank, column])
        determinant = determinant * value % prime
        values[rank, column:] = values[rank, column:] * pow(value, -1, prime) % prime
        factors = values[rank + 1:, column].copy()
        values[rank + 1:, column:] = (
            values[rank + 1:, column:] - factors[:, None] * values[rank, column:]
        ) % prime
        pivots.append(column)
        rank += 1
        if rank == rows:
            break
    minor = ((-determinant if swaps % 2 else determinant) % prime) if rank == rows else None
    return rank, pivots, minor


def generator_record(polynomial, degree, order):
    return {"inertia_derivative_order": order, "homogeneous_degree": degree,
            "terms": [{"powers": list(powers), "coefficient": str(coefficient)}
                      for powers, coefficient in polynomial.terms()]}


def certify(generators, variables, degree=9, prime=101):
    matrix = macaulay_matrix([(polynomial, homogeneous_degree) for polynomial, homogeneous_degree, _ in generators],
                             variables, degree, prime)
    rank, pivots, determinant = modular_row_rank(matrix, prime)
    complete = rank == matrix.shape[0]
    if complete:
        # Rebuild the selected square minor from the original, unmodified matrix.
        check_rank, _, check_determinant = modular_row_rank(matrix[:, pivots], prime)
        require(check_rank == rank and check_determinant == determinant != 0,
                "The selected integer minor does not reproduce the rank witness")
    return {"status": "excluded" if complete else "unresolved",
            "field": "Rationals", "modular_prime": prime, "homogeneous_matrix_degree": degree,
            "matrix_shape": list(matrix.shape), "rank_mod_prime": rank,
            "pivot_columns": pivots if complete else [], "minor_determinant_mod_prime": determinant,
            "variables": [str(variable) for variable in variables], "homogenizing_variable": "h",
            "row_order": "Descending lexicographic exponent tuples of the fixed homogeneous degree",
            "column_order": "Generator order, then descending lexicographic multiplier tuples",
            "generators": [generator_record(*generator) for generator in generators],
            "interpretation": ("A full row rank integer minor excludes every common projective zero over characteristic zero"
                               if complete else "A deficient modular rank does not establish a physical velocity candidate")}


def certify_with_primes(generators, variables, degree=9, primes=(101, 103, 107)):
    """Retry a deficient reduction without inferring a characteristic zero root."""
    trials = []
    for prime in dict.fromkeys(primes):
        certificate = certify(generators, variables, degree, prime)
        trials.append({"prime": prime, "degree": degree, "rank": certificate["rank_mod_prime"]})
        if certificate["status"] == "excluded":
            break
    if not trials:
        raise ValueError("At least one modular prime is required")
    return certificate, trials


def verify_saved(certificate):
    variables = sp.symbols(" ".join(certificate["variables"]))
    if len(certificate["variables"]) == 1:
        variables = (variables,)
    generators = []
    for record in certificate["generators"]:
        expression = sum(sp.Integer(term["coefficient"]) * sp.prod(variable**power for variable, power in
                         zip(variables, term["powers"])) for term in record["terms"])
        generators.append((sp.Poly(expression, *variables, domain=sp.ZZ), record["homogeneous_degree"]))
    matrix = macaulay_matrix(generators, variables, certificate["homogeneous_matrix_degree"], certificate["modular_prime"])
    require(list(matrix.shape) == certificate["matrix_shape"], "Saved matrix dimensions disagree with the generators")
    pivots = certificate["pivot_columns"]
    require(len(pivots) == matrix.shape[0], "The saved certificate is not a full row rank witness")
    rank, _, determinant = modular_row_rank(matrix[:, pivots], certificate["modular_prime"])
    require(rank == matrix.shape[0] and determinant == certificate["minor_determinant_mod_prime"] != 0,
            "The saved minor does not verify")
    return True
