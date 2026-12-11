from pathlib import Path
from tempfile import TemporaryDirectory
from fractions import Fraction
from generate_triangle_independent_jet_checkpoints import write_table,lean_value
import sys
h,t=map(int,sys.argv[1:3]);ns=f'SaariVerification.IndependentPhysicalShape.IntegerGrid.Scale{h}Angle{t}'
tag=f'FiniteTriangleIndependentScale{h}Angle{t}Jet';src=Path('SaariVerification')
with TemporaryDirectory() as temp:
    X,Y,WX,WY,r,e=write_table(h,t,3,Path(temp)/'positions.lean',include_positions=True)
wp=WX[0]/4;wm=WY[0]/4
wp4=-sum((4*wp-X[i][0])*e[i][0]**3 for i in range(3))/6
wm4=-sum(4*wm*e[i][0]**3 for i in range(3))/6
moment=wp*wm4+(WX[2]/4)*(WY[2]/4)+wp4*wm
b=-(12*moment+sum(X[i][0]*Y[i][2]+X[i][1]*Y[i][1] for i in range(3)))
def recovery(i):
    j=(i+1)%3
    dx=lambda k:X[j][k]-X[i][k]
    dy=lambda k:Y[j][k]-Y[i][k]
    u=dx(0)*dy(1)+dx(1)*dy(0);v=dx(0)*dy(2)+dx(1)*dy(1)
    return -r[i][0]**3*v/2+Fraction(3,8)*r[i][0]**5*u**2
c=-2*(sum(recovery(i) for i in range(3))+sum(es[1] for es in e))
force=lambda i:sum((Y[j][0]-Y[i][0])*r[k][0]**3 for k,(a,j0) in enumerate([(0,1),(1,2),(2,0)]) if i in (a,j0) for j in [j0 if i==a else a])
assert sum(Y[i][0]*X[i][2] for i in range(3))==b
assert sum(force(i)*X[i][2] for i in range(3))==c
header=f'namespace {ns}\nopen TriangleJetSeed TriangleJetCoefficients\nnoncomputable section\nset_option maxHeartbeats 0\nset_option maxRecDepth 1000000\n'
end=f'\nend\nend {ns}\n'
def write(name,body):
    p=src/(name+'.lean')
    if not p.exists() or p.read_text()!=body:p.write_text(body)
data='\n'.join(f'def stored{name} : Frac := '+lean_value(v) for name,v in [('Inertia',b),('Potential',c),('Plus4',wp4),('Minus4',wm4)])
write(tag+'PairingData',f'import SaariVerification.{tag}Data\nimport SaariVerification.FiniteTriangleIndependentCommonDenominatorCheck\n\n'+header+'\n'+data+end)
for name,term in [('Plus4',f'(fourthExteriorPositionWith scalars (seedAt {h-1} {t})).1'),('Minus4',f'(fourthExteriorPositionWith scalars (seedAt {h-1} {t})).2')]:
    write(tag+'Pairing'+name,f'import SaariVerification.{tag}PairingData\n\n'+header+f'\ntheorem exact{name} : {term} = stored{name} := by\n  apply eq_of_equalWithDen denseDen denseDen_eq\n  decide +kernel\n'+end)
p=f'(withFourthPositions scalars (seedAt {h-1} {t}) (ofReplayTable table))'
for name,term in [('Inertia',f'inertiaRecoveryValue {p}'),('Potential',f'potentialRecoveryValue scalars (seedAt {h-1} {t}) {p}')]:
    imports=f'import SaariVerification.{tag}PairingData\n'
    proof='  apply eq_of_equalWithDen denseDen denseDen_eq\n  decide +kernel'
    if name=='Inertia':
        imports+=''.join(f'import SaariVerification.{tag}Pairing{p}\n' for p in ['Plus4','Minus4'])
        proof='  unfold withFourthPositions\n  simp only [exactPlus4,exactMinus4]\n'+proof
    write(tag+'Pairing'+name,imports+'\n'+header+f'\ntheorem exactRecovery{name} : {term} = stored{name} := by\n'+proof+'\n'+end)
old=(src/(tag+'Local2KnownX.lean')).read_text()
old=old.replace(f'import SaariVerification.{tag}Row0',f'import SaariVerification.{tag}PairingInertia\nimport SaariVerification.{tag}PairingPotential\nimport SaariVerification.{tag}Row0').replace('theorem prefix1_checked','theorem pairing_prefix1').replace('prefix1_checked local2_y','pairing_prefix1 local2_y').replace('theorem known_local2_x','theorem pairing_local2_x')
a='  fin_cases i <;> apply eq_of_equalWithDen'
old=old.replace(a,'  unfold recoveredFromTable\n  rw [TriangleJetSeed.recoverFromPairings_eq,exactRecoveryInertia,exactRecoveryPotential]\n'+a)
write(tag+'Local2PairingX',old)
