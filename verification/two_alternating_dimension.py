"""Verify two independent mass equations for two alternating crossing rows.

The second-order resonance fixes q squared. Reduce the third and fourth
inertia equations to expressions affine in q, eliminate their common real
center, and compare the resulting exact mass polynomials with Singular.
"""

import argparse
import subprocess

from cycle_center_arithmetic import cleared_inertia_coefficients
from general_cycle_coefficients import symbolic_unequal_index_series
from rectangle_pilot import require


def singular_polynomial(value, conjugated=False):
    terms = []
    sign = -1 if conjugated else 1
    for (mass, radius, fraction), coefficient in value.items():
        powers = coefficient.to_list()[::-1]
        factor = "+".join(f"({entry*sign**k})*I^{k}" for k, entry in enumerate(powers) if entry)
        if factor:
            terms.append(f"({factor})*l^{mass}*b^{radius}*e^{fraction}")
    return "+".join(terms) or "0"


def verify_two_alternating_dimension(executable):
    series = symbolic_unequal_index_series()
    equations = series.constraints((-1, -1), 4)
    third, fourth = [cleared_inertia_coefficients(equations[f"inertia {order}"])
                     for order in (3, 4)]
    require(all((center == 0 and abs(power) <= 2) or (center == 1 and power == 0)
                for center, power in third), "The third-order elimination has the stated degrees")
    require(all(center in (0, 1) and abs(power) <= 4 for center, power in fourth),
            "Fourth-order inertia is affine in C with bounded Laurent support")
    zero = third[0, 0].ring.zero
    source = ["ring rr=(0,I),(l,b,e),dp;", "minpoly=I^2+1;"]
    for order, coefficients in ((3, third), (4, fourth)):
        for center in (0, 1):
            for power in range(-4, 5):
                if order == 3 and abs(power) > 2:
                    continue
                name = f"v{order}c{center}q{power+4}"
                value = coefficients.get((center, power), zero)
                source.append(f"poly {name}={singular_polynomial(value)};")
                if order == 3:
                    source.append(f"poly {name}b={singular_polynomial(value, conjugated=True)};")
    source.append("""
poly A=-b^2*(1-I*l^3); poly B=3*(1+I*l^5);
poly Ab=-b^2*(1+I*l^3); poly Bb=3*(1-I*l^5);
poly allowed=l*b*e*(1-e)*(2*e-1)*(1+l^2)*(4+b^3)*A*B*Ab*Bb;
proc strip(poly p, poly factors)
{
  poly g;
  while (p!=0)
  {
    g=gcd(p,factors);
    if (deg(g)==0) { return(p); }
    p=p/g;
  }
  return(p);
}
poly P=v3c1q4*A*B;
poly Pb=v3c1q4b*Ab*Bb;
poly U=v3c0q2*B^2+v3c0q4*A*B+v3c0q6*A^2;
poly Ub=v3c0q2b*Bb^2+v3c0q4b*Ab*Bb+v3c0q6b*Ab^2;
poly V=v3c0q3*B^2+v3c0q5*A*B;
poly Vb=v3c0q3b*Bb^2+v3c0q5b*Ab*Bb;
poly t=U*Pb-Ub*P;
poly x=V*Pb;
poly y=Vb*P;
poly reality=strip((t^2*B*Bb+x^2*A*Bb-y^2*Ab*B)^2-4*t^2*x^2*A*B*Bb^2,allowed);
""")
    for center in (0, 1):
        for parity in (0, 1):
            # Multiply by A^2 B^2 while reducing q^2 to A/B.
            terms = [f"v4c{center}q{power+4}*A^{2+power//2}*B^{2-power//2}"
                     for power in range(-4, 5) if power % 2 == parity]
            source.append(f"poly f{center}{parity}={'+'.join(terms)};")
    source.append("""
poly M=B*(f00*P-f10*U)-A*f11*V;
poly N=B*(f01*P-f10*V-f11*U);
poly fourth=strip(B*M^2-A*N^2,allowed);
poly common=gcd(reality,fourth);
if (deg(reality)<=0 || deg(fourth)<=0 || common==0 || deg(common)>0)
{
  print("Unexpected common factor");
  quit;
}
proc restrict_fraction(poly value, poly numvalue, poly denvalue)
{
  matrix coefficients=coef(value,e);
  intvec weights=0,0,1;
  int top_power=deg(value,weights);
  int column;
  int exponent;
  poly restricted;
  for (column=1;column<=ncols(coefficients);column++)
  {
    exponent=leadexp(coefficients[1,column])[3];
    restricted=restricted+coefficients[2,column]*numvalue^exponent*denvalue^(top_power-exponent);
  }
  return(restricted);
}
poly total=b^3*(1+l^2);
poly repeated_allowed=l*b*(1+l^2)*(4+b^3)*(total-4)*(total-8)*A*B*Ab*Bb;
list numerators=4,total-4;
int choice;
poly repeated_first;
poly repeated_second;
for (choice=1;choice<=size(numerators);choice++)
{
  repeated_first=strip(restrict_fraction(reality,numerators[choice],total),repeated_allowed);
  repeated_second=strip(restrict_fraction(fourth,numerators[choice],total),repeated_allowed);
  common=gcd(repeated_first,repeated_second);
  if (common==0 || deg(common)>0)
  {
    print("Unexpected repeated-pair factor");
    quit;
  }
}
print("Verified codimension at least two for two alternating rows");
print("Verified finiteness for mixed repeated pairs with two alternating rows");
quit;
""")
    result = subprocess.run([executable, "-q"], input="\n".join(source), text=True,
                            capture_output=True, check=True)
    expected = ("Verified codimension at least two for two alternating rows\n"
                "Verified finiteness for mixed repeated pairs with two alternating rows")
    require(result.stdout.strip() == expected
            and not result.stderr, f"The two mass eliminations failed\n{result.stdout}{result.stderr}")
    print(result.stdout, end="", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--singular", default="Singular", help="path to Singular executable")
    verify_two_alternating_dimension(parser.parse_args().singular)
