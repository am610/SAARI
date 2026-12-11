import SaariVerification.DenseModularCertificate

namespace SaariVerification.RectangleCertificates

/-!
The four normalized cleared seventh coefficients come from integer polynomial
replay at the velocity triples used to recover the mixed linear row.
-/

def mixedSeventhSampleScale : ℤ := 28080942094923628346417748625843272293673393510514090919560220377544694885275175919777360778255919292900161567350502483693319409586302909130067471188808255348405302980333446288392893583258937572015517099622400000000000000000000000000000000000000000000000000000000000

def mixedSeventhSample0Coefficients : List ℤ :=
  [-75, 0, 300, -72, -475, -594, 4976, 1494, 26145, -1818, 3740, -8370, -14895, -3222, -8960, 1026,
   26271, -126, 7300, 162, -10625, 0, -3600, 0, 75, 0, -300, 0, 75]

def mixedSeventhSample1Coefficients : List ℤ :=
  [-600, 0, 2400, -144, -1400, -1188, 31552, 2988, 118440, -3636, -41120, -16740, -222840, -6444,
   -17920, 2052, 245592, -252, 63200, 324, -87400, 0, -28800, 0, 600, 0, -2400, 0, 600]

def mixedSeventhSample2Coefficients : List ℤ :=
  [-150, 0, 600, -144, 6250, -1188, 62752, 2988, 191490, -3636, 156280, -16740, -29790, -6444, -166720,
   2052, -86658, -252, -38200, 324, -28450, 0, -7200, 0, 150, 0, -600, 0, 150]

def mixedSeventhSample3Coefficients : List ℤ :=
  [-150, 0, 600, -144, -10550, -1188, -38048, 2988, -43710, -3636, -78920, -16740, -29790, -6444,
   68480, 2052, 148542, -252, 62600, 324, -11650, 0, -7200, 0, 150, 0, -600, 0, 150]

end SaariVerification.RectangleCertificates
