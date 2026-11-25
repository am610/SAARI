"""Exclude same-index cycles for all triply repeated positive masses.

Start from the two exact mass-fraction candidates of one_equal_cycle.py.
Recover the leading amplitude ratio with a linear subresultant, enclose
the signed roots with Arb, and construct the equal-index Newton series
through order five. Real center inertia gives a nonzero interval
resultant at each of the two fractions.
"""

from itertools import product

from flint import acb, acb_poly, arb, ctx
import sympy as sp

from one_equal_cycle import verify_one_equal_cycle
from rectangle_pilot import require


def evaluate(poly, parameter):
    value = arb(0)
    for coefficient in poly.all_coeffs():
        value = value*parameter+arb(str(coefficient))
    return value


def coefficient(left, right, order):
    return sum((left[k]*right[order-k] for k in range(order+1)), acb_poly())


def inverse_cube(square):
    coefficients = [acb_poly([1])]
    for order in range(1, len(square)):
        derivative = sum(((2*order+k)*square[k]*coefficients[order-k]
                          for k in range(1, order+1)), acb_poly())
        coefficients.append(derivative*acb(-arb(1)/(2*order)))
    return coefficients


def equal_index_inertia_for_pairs(masses, amplitudes, roots, center_constant, fast_sum, maximum):
    """Construct the equal-frequency inertia polynomials for two mass pairs."""
    totals = tuple(map(sum, masses))
    inverse_totals = tuple(acb(1/total) for total in totals)
    reduced = tuple(acb(first*second/total)
                    for (first, second), total in zip(masses, totals, strict=True))
    center_reduced = acb(totals[0]*totals[1]/sum(totals))
    radius_squared = acb((totals[1]/totals[0]).root(3)**2)
    offsets = tuple((acb(second/total), acb(-first/total))
                    for (first, second), total in zip(masses, totals, strict=True))
    p, q = amplitudes
    fast = [[acb_poly([p])], [acb_poly([1/p])]]
    slow = [[acb_poly([q])], [acb_poly([radius_squared/q])]]
    center = [[center_constant], [acb_poly([1])]]
    zero = acb_poly()

    def inertia(order):
        return (coefficient(*fast, order)*reduced[0]+coefficient(*slow, order)*reduced[1]
                +coefficient(*center, order)*center_reduced)

    results = []
    for order in range(1, maximum+1):
        for component in fast+slow+center:
            component.append(zero)
        forces = []
        for binary, square_inverse in ((fast, acb(1)), (slow, 1/radius_squared)):
            square = [coefficient(*binary, k)*square_inverse for k in range(order+1)]
            terms = inverse_cube(square)
            forces.append([-4*coefficient(axis, terms, order) for axis in binary])

        outer = [zero, zero]
        for i, j in product(range(2), repeat=2):
            a, b = offsets[0][i], offsets[1][j]
            plus = [fast[0][k]*a-slow[0][k]*b-(center[0][k-2] if k >= 2 else zero)
                    for k in range(order)]
            minus = [-center[1][k]+(fast[1][k-2]*a-slow[1][k-2]*b if k >= 2 else zero)
                     for k in range(order)]
            root = roots[2*i+j]
            square = [coefficient(plus, minus, k)*root**2 for k in range(order)]
            terms = inverse_cube(square)
            weight = 4*inverse_totals[0]*root**3
            for axis, values in enumerate((plus, minus)):
                binary_shift, center_shift = (3, 1) if axis == 0 else (1, 3)
                if order >= binary_shift:
                    force = coefficient(values, terms, order-binary_shift)*weight
                    forces[0][axis] -= force*acb(masses[1][j]*(1 if i == 0 else -1))
                    forces[1][axis] += force*acb(masses[0][i]*(1 if j == 0 else -1))
                if order >= center_shift:
                    center_weight = weight*sum(inverse_totals)*acb(masses[0][i]*masses[1][j])
                    outer[axis] += coefficient(values, terms, order-center_shift)*center_weight
        for axis, value in zip(center, outer, strict=True):
            axis[order] = value*acb(-arb(1)/order**2)

        off_diagonal = -6
        left, right = -order*(order-4)-6, -order*(order+4)-6
        for pair, binary in enumerate((fast, slow)):
            f, g = (force*(1/axis[0][0]) for force, axis in zip(forces[pair], binary, strict=True))
            if order == 2:
                amplitude_sum = fast_sum if pair == 0 else inertia(order)*(-1/(reduced[1]*radius_squared))
                plus = (f-off_diagonal*amplitude_sum)*acb(arb(1)/4)
                minus = amplitude_sum-plus
            else:
                inverse_determinant = acb(arb(1)/(left*right-off_diagonal**2))
                plus = (right*f-off_diagonal*g)*inverse_determinant
                minus = (left*g-off_diagonal*f)*inverse_determinant
            binary[0][order] = plus*binary[0][0]
            binary[1][order] = minus*binary[1][0]
        results.append(inertia(order))
    return results


def equal_index_inertia(fraction, leading_ratio, roots, center_constant, fast_sum, maximum):
    masses = ((arb(1), arb(1)), (arb(1), fraction/(1-fraction)))
    return equal_index_inertia_for_pairs(masses, (acb(-2), -leading_ratio), roots,
                                        center_constant, fast_sum, maximum)


def quadratic_resultant(first, second):
    """Return the Sylvester determinant for two polynomials of degree at most two."""
    a, b, c = reversed(first)
    d, e, f = reversed(second)
    return (a*f-c*d)**2-(a*e-b*d)*(b*f-c*e)


def verify_triply_repeated_equal_index():
    factor, equations, T = verify_one_equal_cycle()
    parameter = factor.gens[0]
    linear, = (term for term in sp.subresultants(*equations, T) if sp.degree(term, T) == 1)
    leading, constant = [sp.Poly(coefficient, parameter) for coefficient in sp.Poly(linear, T).all_coeffs()]
    intervals = factor.intervals(inf=0, sup=1, eps=sp.Rational(1, 10**75))
    (lo, hi), _ = intervals[0]
    with ctx.workprec(320):
        lesser_fraction = arb(str((lo+hi)/2), str((hi-lo)/2))
        denominator = evaluate(leading, lesser_fraction)
        require(not denominator.contains(0), "The linear subresultant determines the amplitude ratio")
        ratio_squared = -evaluate(constant, lesser_fraction)/denominator
        require(ratio_squared < 0, "The amplitude ratio is purely imaginary")
        t = acb(0, (-ratio_squared).sqrt())
        # Exchanging the columns sends r to 1-r and t to -t.
        # Conjugation restores the same choice of positive imaginary t.
        for fraction in (lesser_fraction, 1-lesser_fraction):
            s = 1-fraction
            squares = (1-t*acb(fraction), 1+t*acb(s), -1-t*acb(fraction), -1+t*acb(s))
            principal = [1/square.sqrt() for square in squares]
            admissible = []
            for tail in product((-1, 1), repeat=3):
                signed = [root*sign for root, sign in zip(principal, (1,)+tail, strict=True)]
                z, u, v, w = signed
                potential = acb(s)*(z+v)+acb(fraction)*(u+w)
                fifth = z**5-u**5-v**5+w**5
                if potential.contains(0) and fifth.contains(0):
                    admissible.append(signed)
            require(len(admissible) == 1, "Only one signed root pattern satisfies both constraints")
            roots = admissible[0]

            zero, one = acb_poly(), acb_poly([1])
            third = equal_index_inertia(fraction, t, roots, zero, zero, 3)[2][0]
            center_term = equal_index_inertia(fraction, t, roots, one, zero, 3)[2][0]-third
            sum_term = equal_index_inertia(fraction, t, roots, zero, one, 3)[2][0]-third
            require(not sum_term.contains(0), "Third-order inertia determines the fast resonant sum")
            center = acb_poly([0, 1])
            fast_sum = (center*center_term+acb_poly([third]))*(-1/sum_term)
            _, _, _, fourth, fifth = equal_index_inertia(fraction, t, roots, center, fast_sum, 5)
            require(fourth.degree() <= 2 and fifth.degree() <= 2,
                    "The two remaining inertia coefficients are at most quadratic")
            resultant = quadratic_resultant([fourth[i].real for i in range(3)],
                                            [fifth[i].real for i in range(3)])
            require(not resultant.contains(0), "The two real inertia polynomials have no common root")
            print(f"Excluded the equal-index triple-mass cycle at fraction {float(fraction.mid()):.8f}.", flush=True)


if __name__ == "__main__":
    verify_triply_repeated_equal_index()
