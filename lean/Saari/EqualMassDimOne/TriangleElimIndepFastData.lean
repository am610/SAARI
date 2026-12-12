import Saari.EqualMassDimOne.TriangleElimIndepData
import Saari.EqualMassDimOne.TriangleElimIndepFastProf

/-! # Equal-Mass, dimension one: independent profile, data of the fast heavy checks -/

namespace Saari.EqualMass
namespace Elim
namespace IndepData
open Fast

def tCx : List (List ℕ) := [[798,805,810,807,814,819,815,821,827],[1360,1370,1377,1379,1382,1386,1387,1392,1397,1397,1400,1404,1404,1410,1414],[1475,1482,1486,1489,1492,1497,1498,1503,1507,1507,1512,1517,1516,1521,1525]]
def bqx : List (List ℕ) := [[40,39,39,0,0],[52,51,51,0,0],[77,76,75,75,75],[89,88,88,87,87]]
def bhx : List (List ℕ) := [[4,2,2,0,0],[4,2,2,0,0],[6,4,4,2,2],[6,4,4,2,2]]
/-- Bit bounds of the coefficients of the `w`-slices (the width bound `2 ^ (wd - 1)` is too weak
for `j = 5`: it gives `2 M ≥ 2 ^ L`). -/
def bmx : List (List ℕ) :=
  [[179,173,174,0,0],[235,225,227,0,0],[352,345,347,341,341],[408,401,402,393,394]]

/-- Extra data of the fast checks of the independent profile. -/
def iy : FX where
  pl := fun m => if m = 2 then (180, FDataIndep.F2.2) else if m = 3 then
    (236, FDataIndep.F3.2) else if m = 4 then (353, FDataIndep.F4.2) else (409, FDataIndep.F5.2)
  bq := fun m => tab2 bqx (m - 2)
  bh := fun m => tab2 bhx (m - 2)
  bm := fun m => tab2 bmx (m - 2)
  tC := fun j => tab2 tCx (j - 3)

theorem hFy (m : ℕ) : prof.F m = unpackLitE (iy.pl m) := by
  show (if m = 2 then _ else _) = unpackLitE (if m = 2 then _ else _)
  split_ifs <;> rfl

end IndepData
end Elim
end Saari.EqualMass
