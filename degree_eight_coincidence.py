"""Replay the exact finite-zero restrictions at signed-distance degree four.

Enumerate the equality graphs of the two circular coordinates and check
the Puiseux balances and degree-limited order ratios in the manuscript.
"""

from itertools import combinations, product

from sympy import Rational, cancel, expand, solve, symbols

from rectangle_pilot import require


def verify_zero_graphs():
    edges = tuple(combinations(range(4), 2))
    partitions = [(0,)]
    for _ in range(3):
        partitions = [group+(value,) for group in partitions for value in range(max(group)+2)]
    classes = [frozenset((i, j) for i, j in edges if group[i] == group[j])
               for group in partitions if len(set(group)) > 1]
    graph_sizes = set()
    for plus, minus in product(classes, repeat=2):
        graph, true = plus | minus, plus & minus
        graph_sizes.add(len(graph))
        if len(graph) == 4:
            degrees = [sum(i in edge for edge in graph) for i in range(4)]
            if sorted(degrees) == [2]*4:
                require(not true, "a four-cycle cannot include a true edge")
            else:
                require(sorted(degrees) == [1, 2, 2, 3], "four-edge graph must be cycle or attached triangle")
                eligible = frozenset((i, j) for i, j in graph if degrees[i] == degrees[j] == 2)
                require(true <= eligible and len(true) <= 1, "possible true edge in attached triangle")
        if len(graph) == 5:
            require(len(plus) == len(minus) == 3 and len(true) == 1, "five edges require two overlapping triples")
    require(4 in graph_sizes and 5 in graph_sizes and 6 not in graph_sizes, "graph sizes at nonzero inertia")


def verify_degree_ratios():
    ratios = {Rational(numerator, denominator) for denominator in range(2, 5)
              for numerator in range(1, denominator)}
    require({ratio for ratio in ratios if Rational(1, 2) <= ratio < Rational(2, 3)} == {Rational(1, 2)},
            "attached edge ratio with unit triangle order")
    nonreal_ratios = {Rational(numerator, denominator) for denominator in range(2, 3)
                      for numerator in range(1, denominator)}
    require(Rational(5, 6) not in ratios and Rational(1, 3) not in nonreal_ratios,
            "degree bounds at a finite point and at a nonreal point")
    above_half = {ratio for ratio in ratios if ratio > Rational(1, 2)}
    require(above_half == {Rational(2, 3), Rational(3, 4)}, "remaining orders with five edges")
    for b_ratio in above_half:
        threshold = (5-4*b_ratio)/3
        eligible = {Rational(numerator, b_ratio.q) for numerator in range(1, b_ratio.q)
                    if Rational(numerator, b_ratio.q) >= threshold}
        if b_ratio == Rational(2, 3):
            require(not eligible, "denominator three cannot balance the minus force")
        else:
            require(eligible == {Rational(3, 4)} and threshold < Rational(3, 4) and 1-b_ratio < threshold,
                    "denominator four gives a unique overly singular force")


def verify_force_balances():
    p, r, h = symbols("p r h", positive=True)
    require(solve(p-2+3*p/2, p) == [Rational(4, 5)], "uniform attached triangle exponent")
    require(solve(r-1-(2-3*r/2), r) == [Rational(6, 5)], "true-pair attached triangle exponent")
    lambda_half = Rational(1, 2)*Rational(-1, 2)
    lambda_five_quarters = Rational(5, 4)*Rational(1, 4)
    require(1-lambda_half/(2*lambda_five_quarters) == Rational(7, 5), "potential correction multiplier")

    a1, a2, b1, b2 = symbols("a1 a2 b1 b2", positive=True)
    interval_difference = expand((a1+a2)*(b1+b2)**3-a1*b1**3)
    require(interval_difference.is_positive, "the two extreme-body force magnitudes differ")

    require(solve((r-2*h, h-2+3*r/2), (r, h)) == {r: 1, h: Rational(1, 2)},
            "three maximal edges force a linear nontrue separation")
    require(expand((r-2+2*h).subs(h, 2-3*r/2)) == 2-2*r,
            "a disjoint maximal pair gives too singular a derivative")
    b = r-(2-3*r/2)
    require(cancel((2-b)/(3*r/2)-(5-4*b/r)/3) == 0, "required five-edge order ratio")


if __name__ == "__main__":
    verify_zero_graphs()
    verify_degree_ratios()
    verify_force_balances()
    print("Verified the finite degree-eight graph, order, and coefficient checks.")
