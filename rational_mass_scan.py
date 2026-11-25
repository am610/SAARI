"""Exhaust the arithmetic invariant tie test for bounded primitive mass totals.

Generate only pair totals that can have a rational J=U L^2. Two such
partitions share one body, so range over its integer mass and recover
the other three. Compare the rational invariants by cross multiplication.
The default bound is the one reported in the manuscript.
"""

import argparse
from collections import defaultdict
from math import gcd


def rational_cuts(limit):
    cuts = defaultdict(set)
    root_bound = 1
    while root_bound**3 < 2*limit:
        root_bound += 1
    for frequency in (1, 2):
        for numerator in range(1, root_bound):
            for denominator in range(1, root_bound):
                if gcd(numerator, denominator) != 1:
                    continue
                first_cube = numerator**3
                second_cube = frequency*denominator**3
                common = gcd(first_cube, second_cube)
                first, second = first_cube//common, second_cube//common
                if frequency == 1 and first > second:
                    continue
                total = first+second
                for scale in range(1, limit//total+1):
                    if min(first, second)*scale >= 2:
                        cuts[total*scale].add((first*scale, frequency, numerator, denominator))
    return cuts


def invariant(first_total, frequency, root_numerator, root_denominator,
              first_product, second_product):
    denominator = root_denominator*first_product
    numerator = root_numerator*second_product
    return ((frequency*denominator+numerator)*(denominator+numerator)**2,
            first_total*frequency*root_denominator**3)


def verify_rational_masses(limit):
    checks = 0
    cuts_by_total = rational_cuts(limit)
    for total, cuts in sorted(cuts_by_total.items()):
        options = sorted(cuts)
        for index, first in enumerate(options):
            first_total = first[0]
            for second in options[:index+1]:
                second_total = second[0]
                if first[1] == second[1] == 1:
                    continue
                lower = max(1, first_total+second_total-total+1)
                upper = min(first_total, second_total)
                for a in range(lower, upper):
                    b, c = first_total-a, second_total-a
                    d = total-first_total-second_total+a
                    if len({a, b, c, d}) < 4 or gcd(a, b, c, d) != 1:
                        continue
                    checks += 1
                    first_num, first_den = invariant(*first, a*b, c*d)
                    second_num, second_den = invariant(*second, a*c, b*d)
                    if first_num*second_den == second_num*first_den:
                        raise ArithmeticError(f"Invariant tie at masses {(a, b, c, d)} for cuts {first}, {second}")
    print(f"Verified {checks:,} exact candidate comparisons through primitive mass total {limit:,}.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--limit", default=18000, type=int, help="maximum primitive integer mass total")
    args = parser.parse_args()
    if args.limit < 1:
        parser.error("--limit must be positive")
    verify_rational_masses(args.limit)
