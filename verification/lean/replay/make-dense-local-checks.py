from pathlib import Path
import sys
h,t,j=map(int,sys.argv[1:4])
src=Path('SaariVerification')
tag=f'FiniteTriangleIndependentScale{h}Angle{t}Jet'
ns=f'SaariVerification.IndependentPhysicalShape.IntegerGrid.Scale{h}Angle{t}'
word='Local'+str(j)
for field in ('x','y','wPlus','wMinus','r','e'):
    triple=field in ('x','y','r','e')
    names=[]
    for i in (range(3) if triple else [None]):
        index=f' {i}' if triple else ''
        name=f'dense{j}_{field}'+(str(i) if triple else '')
        names.append(name)
        module=tag+word+'Dense'+field[0].upper()+field[1:]+(str(i) if triple else '')
        p=src/(module+'.lean')
        table='table' if j<=3 else 'highTable'
        data='Data' if j<=3 else 'HighData'
        text=f'''import SaariVerification.{tag}{data}
import SaariVerification.FiniteTriangleIndependentDenseLocalCheck

namespace {ns}
open TriangleJetCoefficients
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem {name} : (localTerms scalars (seedAt {h-1} {t}) (ofReplayTable {table}) {j-1}).{field}{index} =
    (ofReplayTable {table}).{field}{index} {j} := by
  apply local_of_moved den denseDen denseDen_eq.symm scalars (seedAt {h-1} {t}) (ofReplayTable {table}) {j-1}
    (fun _ v P => v.{field}{index} = P.{field}{index} {j})
  apply eq_of_equalAt
  decide +kernel

end {ns}
'''
        if not p.is_file() or text!=p.read_text():p.write_text(text)
