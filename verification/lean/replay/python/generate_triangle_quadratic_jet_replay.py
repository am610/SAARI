"""Export the characteristic-zero (2,3) numerator resultant and its 13 scale evaluations.

Input is the f2 and f3 data in PROFILE6.sing and the integral Lean eliminant
rows. The resultant has scale degree at most 12. Each evaluation keeps slope
and profile root symbolic. The interpolation and the profile carries are checked
by Lean. Use --profile golden or independent.
"""

import argparse
from fractions import Fraction
from math import lcm, prod
from pathlib import Path
import re
from flint import fmpq_poly as Poly

from check_triangle_angular_boundary import SOURCE, boundary_factors, coefficient_row
from generate_triangle_angular_quartic import data, multiply, coefficients


def add(x,y,sign=1):
    return [(x[i] if i<len(x) else 0*Poly([1])) + sign*(y[i] if i<len(y) else 0*Poly([1]))
            for i in range(max(len(x),len(y)))]


def scaled(xs,s): return [v*s for v in xs]


def read_jet(line, degree=2):
    terms = {}
    for match in re.finditer(r'(?:^|\+)\(((?:\([-+\d/]+\)(?:\*al\^\d+)?\+?)+)\)((?:\*[qhw]\^\d+)*)',line):
        fields = {v:int(n) for v,n in re.findall(r'\*([qhw])\^(\d+)',match[2])}
        parts = {int(k or 0): Fraction(c) for c,k in re.findall(r'\(([-+\d/]+)\)(?:\*al\^(\d+))?',match[1])}
        key = (fields.get('w',0),fields.get('h',0),fields.get('q',0))
        if key in terms: raise ValueError("Repeated jet monomial")
        terms[key] = parts
    # Offset checks catch any text which the coefficient grammar failed to parse.
    pieces=[m.group(0) for m in re.finditer(r'(?:^|\+)\(((?:\([-+\d/]+\)(?:\*al\^\d+)?\+?)+)\)((?:\*[qhw]\^\d+)*)',line)]
    if ''.join(pieces)!=line or max(k[0] for k in terms)!=degree: raise ValueError("Incomplete quadratic jet parse")
    scalar=lcm(*(c.denominator for row in terms.values() for c in row.values()))
    jets=[]
    for angular in range(degree,-1,-1):
        hs=[]
        for h in range(1+max(t[1] for t in terms if t[0]==angular)):
            qs=[]
            for q in range(1+max((t[2] for t in terms if t[:2]==(angular,h)),default=-1)):
                row=terms.get((angular,h,q),{})
                qs.append(Poly([int(scalar*row.get(k,0)) for k in range(max(row,default=-1)+1)]))
            hs.append(qs)
        jets.append(hs)
    return scalar,jets


def val(rows,h):
    p=[]
    for row in reversed(rows):p=add(row,scaled(p,h))
    return p


def coeff_data(name, rows): return data(name,[coefficients(p) for p in rows])


def carry_rows(x,y,modulus):
    result=[]
    for c in add(x,y,-1):
        quotient,remainder=divmod(c,modulus)
        if remainder: raise ArithmeticError("Nonzero profile remainder in the quadratic identity")
        result.append(quotient)
    return result


def module(path, imports, ns, body):
    path.write_text(''.join('import SaariVerification.'+i+'\n' for i in imports)+f'\nnamespace SaariVerification.{ns}\n\nopen Polynomial BivariateIdentityExpr QuadraticJetReplay\n\nset_option maxRecDepth 70000\nset_option maxHeartbeats 12000000\n\n'+body+f'\n\nend SaariVerification.{ns}\n')


def boundary_module(out, ns, modulus, factors, powers, params):
    """Reduce after each product so the profile carries have small degree."""
    table = {'one': [Poly([1])]}
    facts = []
    one = '(.rows [[1]])'
    exprs = {'one': one}
    contents = []
    def step(name, x, y, final=False):
        raw = multiply(table[x], table[y])
        result = [v % modulus for v in raw]
        table[name] = result
        if not final: contents.append(coeff_data(name, result))
        key='carry'+name
        contents.append(coeff_data(key, carry_rows(result, raw, modulus)))
        xx, yy=exprs[x],exprs[y]
        H='['+', '.join(str(int(v)) for v in modulus)+']'
        body=f"""private theorem check_{name} {params} :
    value a q (.rows {name}) = value a q (.mul {xx} {yy}) := by
  apply packed_value_eq a q {H} ha (.rows {name}) (.mul {xx} {yy}) (.rows {key}) 64 (2^768)
  all_goals decide +kernel"""
        contents.append(body)
        facts.append(name)
        exprs[name]='(.rows '+name+')'
        return name
    acc='one'
    for i,k in enumerate(powers):
        if not k: continue
        name=f'factor{i}';den=lcm(*(int(v.denom()) for v in factors[i]))
        table[name]=scaled(factors[i]+[Poly([1])],den);exprs[name]='(.rows '+name+')'
        t=1
        while t<k:
            nxt=f'factor{i}Pow{2*t}'
            name=step(nxt,name,name);t*=2
        acc=step('boundaryRows' if i==6 else f'product{i}',acc,name,final=i==6)
    checks='\n'.join(f'  have h{k} := check_{k} a q ha' for k in facts)
    simplify=' '.join('h'+k for k in facts)
    # Rewrite operations using only equalities for variables in the proof.
    # Keeping the value function opaque avoids unfolding exact integer data.
    body=f"""theorem boundary_identity {params} :
    value a q (.rows boundaryRows) = value a q boundaryExpression := by
{checks}
  simp only [value_mul] at {simplify}
  simp only [boundaryExpression, value_mul, value_pow]
  rw [{', '.join('h'+k for k in reversed(facts))}]
  ring"""
    module(out/(ns+'Boundary.lean'), [ns+'Data'],ns,'\n\n'.join(contents+[body]))


def generate(out,inputs,profile):
    m=profile=='independent'; mode='true' if m else 'false'
    ns=f"FiniteTriangle{profile.capitalize()}QuadraticInput"
    exact=f"FiniteTriangle{profile.capitalize()}ExactAngular"
    source=(inputs/f"{profile}6.sing").read_text().splitlines()
    jets={j:read_jet(next(t for t in source if t.startswith(f'poly f{j}=')).split('=',1)[1].removesuffix(';')) for j in (2,3)}
    modulus,factors=boundary_factors(m)
    exponent=[2,2,0,8,8,8,1]
    denominator=1
    raw=[Poly([1])]
    boundary_expr='(.rows [[1]])'
    defs=[]
    for i,k in enumerate(exponent):
        if not k:continue
        s=lcm(*(int(x.denom()) for x in factors[i]))
        f=scaled(factors[i]+[Poly([1])],s)
        denominator*=s**k
        defs.append(coeff_data(f'factor{i}',f))
        boundary_expr=f'(.mul {boundary_expr} (.pow (.rows factor{i}) {k}))'
        for _ in range(k):raw=multiply(raw,f)
    bound=[p%modulus for p in raw]
    defs += [coeff_data('boundaryRows',bound), 'def boundaryExpression : BivariateIdentityExpr := '+boundary_expr]
    params=f"""{{K : Type*}} [Field K] [CharZero K] (a q : K)
    (ha : (triangleTerminalProfilePolynomial {mode}).eval₂ (Int.castRingHom K) a = 0)"""
    H='['+', '.join(str(int(c)) for c in modulus)+']'
    def proof(x,y,carry,step,bits):
        return (f'  apply packed_value_eq a q {H} ha {x} {y} (.rows {carry}) {step} (2^{bits})\n'
                +'  all_goals decide +kernel')
    for j in (2,3):
        for index,component in zip('ABC',jets[j][1],strict=True):
            names=[]
            for h,row in enumerate(component):
                name=f'jet{j}{index}_{h}';names.append(name);defs.append(coeff_data(name,row))
            defs.append(f'def jet{j}{index} : List (List (List ℤ)) := ['+', '.join(names)+']')
    defs.append('def recorded : List (List (List ℤ)) := ['+', '.join(f'{exact}.row3_{i}' for i in range(9))+']')
    lscalar=denominator*(492075 if m else 19683)
    rscalar=(jets[2][0]*jets[3][0])**2
    names=[f'jet{j}{r}' for j in (2,3) for r in 'ABC']
    args=' '.join('(atScale h '+n+')' for n in names)
    defs.append(f'def left (h : ℤ) : BivariateIdentityExpr := .mul (.rows [[{lscalar}]]) (quadExpr {args})')
    defs.append(f'def right (h : ℤ) : BivariateIdentityExpr := .mul (.rows [[{rscalar}]]) (.mul (.rows boundaryRows) (atScale h recorded))')
    # The scale bounds also register the exact integral clearing factors used to encode the input files.
    defs.append(f'def secondClearing : ℕ := {jets[2][0]}\ndef thirdClearing : ℕ := {jets[3][0]}')
    module(out/(ns+'Data.lean'),['FiniteTriangleQuadraticJetReplay',exact+'3'],ns,'\n\n'.join(defs))
    boundary_module(out,ns,modulus,factors,exponent,params)
    recorded=[coefficient_row(profile.capitalize(),3,h) for h in range(9)]
    for h in range(13):
        a,b,c,d,e,f=[val(row,h) for j in (2,3) for row in jets[j][1]]
        u=add(multiply(a,e),multiply(b,d),-1)
        v=add(multiply(a,f),multiply(c,d),-1)
        w=add(multiply(b,f),multiply(c,e),-1)
        res=scaled(add(multiply(v,v),multiply(u,w),-1),lscalar)
        rhs=scaled(multiply(bound,val(recorded,h)),rscalar)
        carry=carry_rows(res,rhs,modulus);name=f'carry{h}'
        body=coeff_data(name,carry)+f'\ntheorem sample{h} {params} : value a q (left {h}) = value a q (right {h}) := by\n'+proof(f'(left {h})',f'(right {h})',name,256,960 if m else 512)
        use_balanced = m and h >= 6
        if use_balanced:
            body = body.replace('apply packed_value_eq a', 'apply packed_value_eq_balanced a')
        imports = (['FiniteTriangleBalancedPackedJets'] if use_balanced else []) + [ns+'Data']
        module(out/(ns+f'Sample{h}.lean'), imports, ns, body)
    # Keep the final theorem in terms of the data Lean has evaluated.
    Pargs=' '.join(f'(QuadraticJetReplay.scalePolynomial a q {n})' for n in names)
    scalar=f'(({lscalar} : ℤ) : K)'
    rsc=f'(({rscalar} : ℤ) : K)'
    goal=f'''C {scalar} * quadratic {Pargs} =
      C ({rsc} * (triangleAngularExactRow a boundaryRows).eval q) * QuadraticJetReplay.scalePolynomial a q recorded'''
    samples='\n'.join(f'  · exact sample{i} a q ha' for i in range(13))
    body=f'''theorem numerator_identity {params} :
    {goal} := by
  apply assemble22 a q {" ".join(names)} recorded boundaryRows {lscalar} {rscalar} (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  intro i
  fin_cases i
{samples}
'''
    module(out/(ns+'.lean'),[ns+f'Sample{i}' for i in range(13)],ns,body)


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('directory',type=Path)
    parser.add_argument('--profile',choices=('golden','independent'),required=True)
    parser.add_argument('--output',type=Path,default=SOURCE)
    args=parser.parse_args()
    args.output.mkdir(parents=True,exist_ok=True)
    generate(args.output,args.directory,args.profile)
