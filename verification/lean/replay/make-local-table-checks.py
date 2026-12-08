from pathlib import Path
import sys
scale,angle,degree=map(int,sys.argv[1:4])
root=Path('SaariVerification')
label=f'FiniteTriangleIndependentScale{scale}Angle{angle}Jet'
ns=f'SaariVerification.IndependentPhysicalShape.IntegerGrid.Scale{scale}Angle{angle}'
head=f'namespace {ns}\nopen TriangleJetCoefficients\nnoncomputable section\nset_option maxRecDepth 1000000\nset_option maxHeartbeats 0\n'
tail=f'\nend\nend {ns}\n'
groups={'Positions':['x','y','wPlus','wMinus'],'Inner':['r'],'Exterior':['e']}
for j in range(1,degree+1):
    imports=[];names=[]
    for part,fields in groups.items():
        name=label+f'Local{j}'+part
        imports.append(f'import SaariVerification.{name}')
        st=[f'import SaariVerification.{label}Data','import SaariVerification.FiniteTriangleIndependentCommonDenominatorCheck','',head]
        for field in fields:
            triple=field in ['x','y','e','r']
            param=' (i : Fin 3)' if triple else ''
            idx=' i' if triple else ''
            thm=f'local{j}_{field}'
            names.append(thm)
            st.append(f'theorem {thm}{param} : (localTerms scalars (seedAt {scale-1} {angle}) (ofReplayTable table) {j-1}).{field}{idx} = (ofReplayTable table).{field}{idx} {j} := by')
            if triple:st.append('  fin_cases i <;> apply eq_of_equalWithDen denseDen denseDen_eq <;> decide +kernel\n')
            else:st.append('  apply eq_of_equalWithDen denseDen denseDen_eq\n  decide +kernel\n')
        (root/(name+'.lean')).write_text('\n'.join(st)+tail)
    thm=f'theorem local{j}_row : (ofReplayTable table).rowAt {j} = (stepWith scalars (seedAt {scale-1} {angle}) (ofReplayTable table) {j-1}).rowAt {j} := by'
    proof=f'  rw [stepWith_eq_of_localTerms _ _ _ _ '+ ' '.join(names)+']'
    (root/(label+f'Local{j}.lean')).write_text('\n'.join(imports+['',head,thm,proof])+tail)
