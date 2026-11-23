"""Exact elimination in the equal mass reversing symmetry velocity sector."""

import argparse
import hashlib
import json
from pathlib import Path

import sympy as sp

from central_triangle import H, VARIABLES, A, T, W, P, Q
from central_triangle_exception import radical_interval
from rectangle_pilot import require


def build_certificate(path):
    data = json.loads(path.read_text())
    require(sp.sympify(data["central_mass"]) == 1 and data["computed_through_order"] >= 10,
            "The reversing sector calculation needs the equal mass equations through order ten")
    field = sp.QQ.algebraic_field(H)
    derivatives = {}
    for record in data["derivatives"]:
        expression = sum(sp.sympify(term["coefficient"])*sp.prod(variable**power for variable, power in
                         zip(VARIABLES, term["powers"])) for term in record["terms"])
        derivatives[record["inertia_derivative_order"]] = sp.Poly(expression, *VARIABLES, extension=H)
    for order in (5, 7, 9):
        require(sp.expand(derivatives[order].as_expr().subs({A: 0, P: 0})) == 0,
                "An odd derivative does not vanish in the reversing sector")
    kappa, ratio = sp.symbols("kappa r", real=True)
    lam = 1+1/H
    denominator = ratio*ratio+kappa*kappa+4
    constraint = sp.Poly((9+3*H)*kappa*kappa-72*kappa+72+8*H, kappa, extension=H)
    numerators = {}
    for order in (6, 8, 10):
        maximum = (order-2)//2
        value = 0
        for (ia, it, iw, ip, iq), coefficient in derivatives[order].terms():
            if ia or ip:
                continue
            power = it+iw+iq
            require(power % 2 == 0, "An even derivative has an odd velocity power")
            value += coefficient*kappa**it*ratio**iw*lam**(power//2)*denominator**(maximum-power//2)
        reduced = sp.Poly(sp.expand(value), kappa, domain=field.poly_ring(ratio)).rem(
            sp.Poly(constraint.as_expr(), kappa, domain=field.poly_ring(ratio)))
        numerators[order] = sp.Poly(reduced.as_expr(), ratio, domain=field.poly_ring(kappa))
    # Use the polynomial domain throughout. An expression domain resultant
    # can leave uncancelled parameter denominators in intermediate output.
    resultant_ground = numerators[6].rep.resultant(numerators[8].rep)
    resultant = sp.Poly(numerators[6].domain.to_sympy(resultant_ground), kappa, extension=H)
    bezout_s, bezout_t, gcd = sp.gcdex(constraint, resultant)
    require(gcd.degree() == 0 and gcd.LC() != 0,
            "The sixth and eighth derivatives leave an unresolved reversing velocity ratio")
    bezout_s, bezout_t = bezout_s/gcd.LC(), bezout_t/gcd.LC()
    require(sp.Poly(bezout_s*constraint.as_expr()+bezout_t*resultant.as_expr()-1, kappa, extension=H).is_zero,
            "The exact reversing sector Bezout identity failed")
    surviving_kappa = 10-14*H/3
    require(constraint.eval(surviving_kappa) == 0, "The surviving fourth derivative ratio is not exact")
    sixth_control = sp.Poly(sp.expand(numerators[6].as_expr().subs(kappa, surviving_kappa)), ratio, extension=H).monic()
    control_discriminant = sp.simplify(sp.discriminant(sixth_control.as_expr(), ratio))
    control_bound = radical_interval(control_discriminant)
    require(sp.Rational(control_bound["lower"]) > 0, "The claimed seventh order controls are not certified real")
    eighth_control = sp.Poly(sp.expand(numerators[8].as_expr().subs(kappa, surviving_kappa)), ratio, extension=H)
    require(sp.gcd(sixth_control, eighth_control).degree() == 0, "An eighth order control has not been excluded")
    approximations = []
    for root in sp.nroots(sixth_control, n=40):
        mean = sp.sqrt(lam/(root**2+surviving_kappa**2+4)).evalf(35)
        eighth_value = (eighth_control.as_expr().subs(ratio, root)/(root**2+surviving_kappa**2+4)**3).evalf(16)
        approximations.append({"r": str(root.evalf(16)), "t": str((surviving_kappa*mean).evalf(16)),
                               "omega": str((root*mean).evalf(16)), "q": str(mean.evalf(16)),
                               "eighth_derivative": str(eighth_value)})
    return {"schema": 1, "scope": "Equal masses at the triangle and center geometry, all velocities in the a=p=0 reversing sector",
            "source_equations": path.name, "source_sha256": hashlib.sha256(path.read_bytes()).hexdigest(),
            "sector": "a=p=0", "odd_derivatives_identically_zero_through": 9,
            "q_zero_case": "The fourth identity forces t=0, and the second fixes omega**2=1+1/sqrt(3)",
            "nonzero_q_chart": "kappa=t/q, r=omega/q, q**2=(1+1/sqrt(3))/(r**2+kappa**2+4)",
            "fourth_constraint": str(constraint.as_expr()),
            "sixth_numerator": str(numerators[6].as_expr()), "eighth_numerator": str(numerators[8].as_expr()),
            "tenth_numerator": str(numerators[10].as_expr()),
            "sixth_eighth_resultant": str(resultant.as_expr()), "resultant_degree": resultant.degree(),
            "bezout_s": str(bezout_s), "bezout_t": str(bezout_t),
            "identity": "S*fourth_constraint+T*sixth_eighth_resultant=1 over Q(sqrt(3))",
            "nonrigid_reversing_velocities_excluded_through": 8,
            "seventh_order_nonrigid_controls": {
                "a": "0", "p": "0", "kappa": str(surviving_kappa),
                "r_quadratic": str(sixth_control.as_expr()), "r_discriminant": str(control_discriminant),
                "discriminant_positive_bound": control_bound,
                "exact_velocity_definition": "For either real r root take q=sqrt((1+1/sqrt(3))/(r**2+kappa**2+4)), t=kappa*q, omega=r*q",
                "first_seven_derivatives_zero": True, "eighth_derivative_nonzero": True,
                "numerical_illustrations_only": approximations},
            "all_centered_velocities_proved": False}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--equations", type=Path, default=Path("central_triangle_certificate.json"))
    parser.add_argument("--output", type=Path, default=Path("central_triangle_reversing_certificate.json"))
    args = parser.parse_args()
    data = build_certificate(args.equations)
    args.output.write_text(json.dumps(data, indent=2)+"\n")
    print("PASS  Every nonrigid reversing velocity is excluded through order eight")
    print(f"Saved {args.output}")


if __name__ == "__main__":
    main()
