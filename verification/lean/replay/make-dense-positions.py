from pathlib import Path
import subprocess,sys
h,t,j=map(int,sys.argv[1:4])
src=Path('SaariVerification');l=Path(__file__).parent.resolve()
tag=f'FiniteTriangleIndependentScale{h}Angle{t}Jet';ns=f'SaariVerification.IndependentPhysicalShape.IntegerGrid.Scale{h}Angle{t}'
subprocess.run([sys.executable,l/'make-dense-local-checks.py',str(h),str(t),str(j)],check=True)
table='table' if j<=3 else 'highTable'
imports=['import SaariVerification.'+tag+f'Local{j}Dense'+f.upper()+str(i) for f in ['x','y'] for i in range(3)]
if 3<j<6:
    imports+=['import SaariVerification.'+tag+f'Local{j}DenseW'+s for s in ['Plus','Minus']]
body=imports+['',f'namespace {ns}','open TriangleJetCoefficients']
for field in ['x','y']:
    body += [f'theorem staged{j}_{field} (i : Fin 3) : (localTerms scalars (seedAt {h-1} {t}) (ofReplayTable {table}) {j-1}).{field} i = (ofReplayTable {table}).{field} i {j} := by','  fin_cases i',*(f'  · exact dense{j}_{field}{i}' for i in range(3)),'']
for field in ([] if j==6 else ['wPlus','wMinus']):
    proof='rfl' if j==3 else f'dense{j}_{field}'
    body+= [f'theorem staged{j}_{field} : (localTerms scalars (seedAt {h-1} {t}) (ofReplayTable {table}) {j-1}).{field} = (ofReplayTable {table}).{field} {j} := {proof}','']
body += [f'end {ns}','']
def write(p,text):
    if not p.exists() or p.read_text()!=text:p.write_text(text)
write(src/(tag+f'Local{j}DensePositions.lean'),'\n'.join(body))
if j==3:
    n=f'FiniteTriangleIndependentIntegerOrder2Scale{h}Angle{t}'
    text=(src/(n+'Prefix.lean')).read_text().replace('Local3Positions','Local3DensePositions').replace('local3_x','staged3_x').replace('local3_y','staged3_y').replace('prefix_order2','dense_prefix_order2')
    write(src/(n+'DensePrefix.lean'),text)
