"""Replay the exact finite-zero restrictions at signed-distance degree four.

Enumerate the equality graphs of the two circular coordinates and check
the Puiseux balances and degree-limited order ratios in the manuscript.
"""

from itertools import combinations, combinations_with_replacement, product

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


def verify_rational_quartic():
    groups = (((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2)))
    triangles = [set(combinations(vertices, 2)) for vertices in combinations(range(4), 3)]
    for count in range(1, 5):
        for selected in combinations_with_replacement(range(4), count):
            for doubles in product(range(3), repeat=3):
                numbers = [sorted(sum(edge in triangles[index] for index in selected)+double for edge in group)
                           for group, double in zip(groups, doubles)]
                if any(number[-1] > 2 for number in numbers):
                    continue
                if sum(number.count(0) for number in numbers) > 1:
                    continue
                if count == 1:
                    require(all(number in ([0, 1], [1, 2]) for number in numbers),
                            "one triangle leaves either a constant companion or a double zero")
                elif count == 2:
                    require(numbers.count([0, 2]) == 1 and all(number in ([0, 2], [1, 1], [2, 2])
                                                              for number in numbers),
                            "two triangles share one edge with a constant companion")
                elif count == 3:
                    require(len(set(selected)) == 3 and numbers == [[1, 2]]*3 and not any(doubles),
                            "three distinct triangles give one and two zero pairs in each group")
                else:
                    require(numbers == [[2, 2]]*3 and not any(doubles), "four triangles exhaust all zero pairs")

    P, R, a, b, c, d, eta = symbols("P R a b c d eta", nonnegative=True)
    polynomial = expand((a*P+b*R)*(c*P+d*R)+eta*P*R)
    discriminant = polynomial.coeff(P, 1).coeff(R, 1)**2-4*polynomial.coeff(P, 2)*polynomial.coeff(R, 2)
    require(expand(discriminant-((a*d-b*c)**2+eta*(2*(a*d+b*c)+eta))) == 0,
            "positive span-preserving factorization discriminant")

    Q1, Q2, Q3, B, nu1, nu2, ell1, ell2, ell3, alpha = symbols("Q1 Q2 Q3 B nu1 nu2 L1 L2 L3 alpha")
    left = ell1*B+nu2*Q3
    right = ell2*B+nu1*Q3
    require(expand((alpha*Q1-right)*(alpha*Q2-left)-left*right-alpha*ell3*B*Q3
                   -alpha*(alpha*Q1*Q2-left*Q1-right*Q2-ell3*B*Q3)) == 0,
            "product completion for three triangular pairs")


def verify_elliptic_quartic():
    for doubles in product(range(5), repeat=3):
        degrees = [(2+doubles[0], doubles[0]), (1+doubles[1],)*2, (1+doubles[2],)*2]
        if any(value not in (0, 2, 4) for pair in degrees for value in pair):
            continue
        if sum(pair.count(2) for pair in degrees) < 2:
            continue
        require((2, 2) in degrees[1:], "two triangles require a split group of degree-two distances")

    ua, ub, va, vb, g, H = symbols("ua ub va vb g H", nonzero=True)
    a, b = ua+va*g, ub+vb*g
    product_equation = a*b-(a+b)/H
    odd_coefficient = expand(product_equation).coeff(g, 1)
    require(cancel(H*b-1+vb/va*(H*(ua-va*g)-1)-H*odd_coefficient/va) == 0,
            "positive inverse sums force opposite anti-invariant signs")

    va2, vb2, vc2, vd2 = symbols("va2 vb2 vc2 vd2")
    first = -va2+vb2-vc2+vd2
    second = -va2+vb2+vc2-vd2
    require(solve((first, second), (vb2, vd2)) == {vb2: va2, vd2: vc2},
            "the two triangle fibers force equal anti-invariant squares in each pair")

    uc, vc, gamma = symbols("uc vc Gamma", positive=True)
    inverse_sum = 1/(ua+va*g)+1/(ua-va*g)
    require(cancel(inverse_sum-2*ua/(ua**2-va**2*g**2)) == 0, "inverse sum of a paired fiber")
    scale = symbols("lambda", positive=True)
    comparison = (uc-vc**2*gamma*ua)-scale*(ua-va**2*gamma*uc)
    require(expand(comparison).coeff(ua) == -gamma*vc**2-scale,
            "proportional inverse-sum denominators require a negative scale")


if __name__ == "__main__":
    verify_zero_graphs()
    verify_degree_ratios()
    verify_force_balances()
    verify_rational_quartic()
    verify_elliptic_quartic()
    print("Verified the finite degree-eight checks and rational and elliptic quartic exclusions.")
