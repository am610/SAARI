"""Certify rigidity around two genuine invariant ties at masses (1, 2, x, 6).

Bracket the two crossings with rigorous real cube roots, check that each
bracket has exactly one possible cross-partition tie, and use interval
Sylvester determinants to exclude its equal-index cycle. The returned
rational intervals also supply reproducible markers for the paper plot.
"""

from fractions import Fraction
from itertools import combinations, product

PARTITIONS = (((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2)))


def partition_values(masses, cube_root):
    """Return the equal-index value and both unequal-index values per partition."""
    root_two = cube_root(2)

    def unequal(fast, slow):
        return (fast+slow/root_two**2)*(fast+root_two*slow)**2

    values = []
    for pairs in PARTITIONS:
        first, second = (masses[i]*masses[j]/cube_root(masses[i]+masses[j]) for i, j in pairs)
        values.append(((first+second)**3, unequal(first, second), unequal(second, first)))
    return values


def determinant(first, second):
    from flint import arb_mat

    first_degree, second_degree = first.degree(), second.degree()
    matrix = arb_mat(first_degree+second_degree, first_degree+second_degree)
    for row in range(second_degree):
        for column in range(first_degree+1):
            matrix[row, row+column] = first[first_degree-column]
    for row in range(first_degree):
        for column in range(second_degree+1):
            matrix[second_degree+row, row+column] = second[second_degree-column]
    return matrix.det()


def certify_tied_slice():
    from flint import arb, arb_poly, ctx

    from equal_index_polynomials import cycle_polynomials
    from rectangle_pilot import require

    def values(x):
        return partition_values((arb(1), arb(2), x, arb(6)), lambda value: arb(value).root(3))

    brackets = []
    with ctx.workprec(768):
        for orientation, endpoints in ((1, ("2.028", "2.030")), (2, ("2.025", "2.027"))):
            lower, upper = map(Fraction, endpoints)

            def difference(x):
                candidates = values(arb(str(x)))
                return candidates[0][0]-candidates[1][orientation]

            require(difference(lower) < 0 and difference(upper) > 0,
                    "The invariant equality has a root between the rational endpoints")
            for _ in range(220):
                middle = (lower+upper)/2
                sign = difference(middle)
                require(not sign.contains(0), "Bisection has a resolved invariant sign")
                if sign < 0:
                    lower = middle
                else:
                    upper = middle
            x = arb(str((lower+upper)/2), str((upper-lower)/2))
            candidates = values(x)
            for i, j in combinations(range(3), 2):
                for first_mode, second_mode in product(range(3), repeat=2):
                    if (i, j, first_mode, second_mode) == (0, 1, 0, orientation):
                        continue
                    gap = candidates[i][first_mode]-candidates[j][second_mode]
                    require(not gap.contains(0), "All other cross-partition candidate pairs are distinct")

            # At the only possible tie, the bounded (1,2) pair has equal indices.
            t = arb_poly([0, 1])
            potential, fifth, _ = cycle_polynomials(t, arb(2)/3, 6/(6+x))
            require(potential.degree() == 12 and fifth.degree() == 17
                    and not potential[12].contains(0) and not fifth[17].contains(0),
                    "The equal-index polynomial degrees are constant on the bracket")
            for second in (potential.derivative(), fifth):
                require(not determinant(potential, second).contains(0),
                        "Neither equal-index condition survives the certified mass interval")
            brackets.append((orientation, lower, upper))
            print(f"Certified rigidity across the invariant tie near x={float(x.mid()):.9f}.", flush=True)
    return brackets


if __name__ == "__main__":
    certify_tied_slice()
