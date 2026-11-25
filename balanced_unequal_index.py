"""Certify the irreducible balanced-partition tie curve and locate an anchor.

Set the ordered masses to (1, x, r, r*y) and eliminate r using the
balanced pair values on 14|23. The lower 13|24 candidate can agree
only on a degree-28 curve over Q(cube root of two). The anchor lies
on that curve with all masses within 1.0063 of each other.
"""

import argparse
import subprocess

from flint import arb, ctx

from rectangle_pilot import require


TIE_CURVE = r"""
ring rr=(0,z),(tau,x,y),dp;
minpoly=z^3-2;
poly N=x^3-x*y^3;
poly D=y^3-x^3*y;
poly U=D+y*N;
poly K=2+(5/2)*z+2*z^2;
poly Mf=x*D+y*N;
poly Ms=D+N;
poly Af=(x*y)^3*Ms;
poly Bs=Mf;
poly first=Af*tau^3-2*Bs;
poly second=U*(Af*(1+(5/2)*tau+2*tau^2)+Bs)-K*y^3*Mf*Ms;
poly residual=resultant(first,second,tau);
poly supported=x*y*N*D*U*Mf*Ms;
poly common;
while (deg(residual)>0)
{
    common=gcd(residual,supported);
    if (deg(common)==0) { break; }
    residual=residual/common;
}
if (deg(residual)!=30 || residual%(x-1)!=0 || residual%(y-1)!=0)
{
    print("Unexpected balanced tie factors");
    quit;
}
poly curve=residual/((x-1)*(y-1));
list factors=factorize(curve,1);
if (size(factors[1])!=1 || deg(factors[1][1])!=28)
{
    print("Unexpected factorization of the degree-28 curve");
    quit;
}
print("Verified irreducible degree-28 balanced tie curve.");
quit;
"""


def verify_tie_factorization(executable):
    result = subprocess.run([executable, "-q"], input=TIE_CURVE, text=True, capture_output=True, check=True)
    require(result.stdout.strip() == "Verified irreducible degree-28 balanced tie curve." and not result.stderr,
            f"Unexpected algebra output\n{result.stdout}{result.stderr}")
    print(result.stdout.strip(), flush=True)


def balanced_tie_anchor():
    """Enclose positive masses at a tie, in the order fast 14 then slow 23."""
    with ctx.workprec(220):
        r = arb("1.003")
        x_lower, x_upper = map(arb, ("1.0021977818718868749", "1.0021977818718868751"))
        y_lower, y_upper = map(arb, ("1.0021991006968224620", "1.0021991006968224628"))
        x = x_lower.union(x_upper)
        y = y_lower.union(y_upper)

        def balance(u, v):
            return v**3*(u+r)-u**3*(1+r*v)

        require(1 < x and x < r and 1 < y and r*y < arb("1.0063"),
                "All masses at the anchor are ordered and within the near-equal bound")
        require(3*y**2*(x+r)-x**3*r > 0 and balance(x, y_lower) < 0 and balance(x, y_upper) > 0,
                "The balanced root is unique and continuous throughout the x interval")

        def balanced_root(u):
            lower, upper = y_lower, y_upper
            for _ in range(45):
                midpoint = (lower+upper)/2
                value = balance(u, midpoint)
                require(not value.contains(0), "Bisect the balanced root with a certified sign")
                if value > 0:
                    upper = midpoint
                else:
                    lower = midpoint
            return lower.union(upper)

        def pair_value(a, b):
            return a*b/(a+b).root(3)

        cube_root = arb(2).root(3)
        a, b = 5*cube_root/2, 2*cube_root**2

        def tie(u):
            d = r*balanced_root(u)
            fast, slow = pair_value(u, d), pair_value(arb(1), r)
            return (fast**3+slow**3+a*fast**2*slow+b*fast*slow**2
                    -(2+a+b)*pair_value(arb(1), d)**3)

        require(tie(x_lower) < 0 and tie(x_upper) > 0,
                "The balanced and lower 13|24 invariant values cross inside the interval")
        print("Verified the positive balanced-tie anchor with c=1.003.", flush=True)
        return r*y, x, r


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--singular", default="Singular", help="path to the Singular executable")
    arguments = parser.parse_args()
    verify_tie_factorization(arguments.singular)
    balanced_tie_anchor()
