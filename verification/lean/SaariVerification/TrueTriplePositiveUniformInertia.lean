import SaariVerification.FiniteTrueTripleUniformEliminants
import Mathlib.Tactic

namespace SaariVerification.TrueTripleEliminants

variable {K : Type*} [Field K] [CharZero K]

def allPositiveInertia12 (z v : K) : K :=
    (-25 / 297 : K) * z ^ 3
      + (1 / 22 : K) * z ^ 2 * v
      + (-4 / 297 : K) * z ^ 2
      + (-5 / 297 : K) * z
      + (27 / 22528 : K) * v ^ 4
      + (-1 / 704 : K) * v ^ 3
      + (1 / 1584 : K) * v ^ 2
      + (-109 / 8019 : K) * v
      + (866 / 216513 : K)

def allPositiveInertia18 (z v : K) : K :=
    (154 / 765 : K) * z ^ 6
      + (-147 / 680 : K) * z ^ 5 * v
      + (12209 / 176715 : K) * z ^ 5
      + (77 / 1360 : K) * z ^ 4 * v ^ 2
      + (-162817 / 4948020 : K) * z ^ 4 * v
      + (3215752 / 33399135 : K) * z ^ 4
      + (1 / 21120 : K) * z ^ 3 * v ^ 3
      + (-1 / 23760 : K) * z ^ 3 * v ^ 2
      + (104701 / 681615 : K) * z ^ 3 * v
      + (-707066 / 386475705 : K) * z ^ 3
      + (603 / 2393600 : K) * z ^ 2 * v ^ 4
      + (-67 / 224400 : K) * z ^ 2 * v ^ 3
      + (-86951 / 2019600 : K) * z ^ 2 * v ^ 2
      + (17385091 / 1001974050 : K) * z ^ 2 * v
      + (119191466 / 13526649675 : K) * z ^ 2
      + (1 / 105600 : K) * z * v ^ 3
      + (-1 / 118800 : K) * z * v ^ 2
      + (1314293 / 27264600 : K) * z * v
      + (-6156341 / 1932378525 : K) * z
      + (69741 / 1225523200 : K) * v ^ 7
      + (-18081 / 153190400 : K) * v ^ 6
      + (2009 / 19148800 : K) * v ^ 5
      + (-2309 / 96940800 : K) * v ^ 4
      + (-11663 / 654350400 : K) * v ^ 3
      + (-436829 / 184036050 : K) * v ^ 2
      + (389951 / 29813840100 : K) * v
      + (14745688 / 40248684135 : K)

set_option maxHeartbeats 6000000 in
theorem allPositiveZeroSpin_inertia_false (z : K)
    (h12 : allPositiveInertia12 z 0 = 0) (h18 : allPositiveInertia18 z 0 = 0) : False := by
  unfold allPositiveInertia12 at h12
  unfold allPositiveInertia18 at h18
  have h12 : allPositiveZeroSpinFirst z = 0 := by
    unfold allPositiveZeroSpinFirst
    linear_combination ((433026 : K)) * (h12)
  have h18 : allPositiveZeroSpinSecond z = 0 := by
    unfold allPositiveZeroSpinSecond
    linear_combination ((19721855226150 : K)) * (h18)
  exact allPositiveZeroSpin_false z h12 h18

set_option maxHeartbeats 6000000 in
theorem allPositivePositiveAxis_inertia_false (w v : K) (hω : w ^ 2 + w + 1 = 0)
    (h12 : allPositiveInertia12 (-(2*w+1)/3) v = 0) (h18 : allPositiveInertia18 (-(2*w+1)/3) v = 0) : False := by
  unfold allPositiveInertia12 at h12
  unfold allPositiveInertia18 at h18
  have h12 : allPositivePositiveAxisFirst w v = 0 := by
    unfold allPositivePositiveAxisFirst
    linear_combination ((443418624 : K)) * (h12 - ((2 / 99 : K) * v
      + (200 / 8019 : K) * w
      + (52 / 8019 : K)) * hω)
  have h18 : allPositivePositiveAxisSecond w v = 0 := by
    unfold allPositivePositiveAxisSecond
    linear_combination ((52754755269427200 : K)) * (h18 - ((67 / 598400 : K) * v ^ 4
      + (-1 / 71280 : K) * v ^ 3 * w
      + (-1693 / 12117600 : K) * v ^ 3
      + (77 / 6885 : K) * v ^ 2 * w ^ 2
      + (15263 / 1363230 : K) * v ^ 2 * w
      + (-168499 / 6816150 : K) * v ^ 2
      + (196 / 6885 : K) * v * w ^ 3
      + (3627314 / 100197405 : K) * v * w ^ 2
      + (-46904204 / 901776645 : K) * v * w
      + (-9474737 / 500987025 : K) * v
      + (9856 / 557685 : K) * w ^ 4
      + (375712 / 14313915 : K) * w ^ 3
      + (50390608 / 2705329935 : K) * w ^ 2
      + (100552112 / 6640355295 : K) * w
      + (155530832 / 33201776475 : K)) * hω)
  exact allPositivePositiveAxis_false w v hω h12 h18

set_option maxHeartbeats 6000000 in
theorem allPositiveNegativeAxis_inertia_false (w v : K) (hω : w ^ 2 + w + 1 = 0)
    (h12 : allPositiveInertia12 ((2*w+1)/3) v = 0) (h18 : allPositiveInertia18 ((2*w+1)/3) v = 0) : False := by
  unfold allPositiveInertia12 at h12
  unfold allPositiveInertia18 at h18
  have h12 : allPositiveNegativeAxisFirst w v = 0 := by
    unfold allPositiveNegativeAxisFirst
    linear_combination ((443418624 : K)) * (h12 - ((2 / 99 : K) * v
      + (-200 / 8019 : K) * w
      + (-148 / 8019 : K)) * hω)
  have h18 : allPositiveNegativeAxisSecond w v = 0 := by
    unfold allPositiveNegativeAxisSecond
    linear_combination ((52754755269427200 : K)) * (h18 - ((67 / 598400 : K) * v ^ 4
      + (1 / 71280 : K) * v ^ 3 * w
      + (-1523 / 12117600 : K) * v ^ 3
      + (77 / 6885 : K) * v ^ 2 * w ^ 2
      + (15229 / 1363230 : K) * v ^ 2 * w
      + (-84292 / 3408075 : K) * v ^ 2
      + (-196 / 6885 : K) * v * w ^ 3
      + (-985970 / 20039481 : K) * v * w ^ 2
      + (7036276 / 180355329 : K) * v * w
      + (16738187 / 409898475 : K) * v
      + (9856 / 557685 : K) * w ^ 4
      + (1908512 / 42941745 : K) * w ^ 3
      + (24846128 / 541065987 : K) * w ^ 2
      + (205376368 / 14608781649 : K) * w
      + (-148540048 / 365219541225 : K)) * hω)
  exact allPositiveNegativeAxis_false w v hω h12 h18

set_option maxHeartbeats 6000000 in
theorem allPositiveNonzeroSpin_inertia_false (z v : K)
    (h15 : (-1575 : K) * z ^ 2
      + (513 : K) * z * v
      + (-152 : K) * z
      + (-105 : K) = 0)
    (h12 : allPositiveInertia12 z v = 0) (h18 : allPositiveInertia18 z v = 0) : False := by
  have hz : z ≠ 0 := by intro hz; rw [hz] at h15; norm_num at h15
  have hRel : v * z = (175 / 57 : K) * z ^ 2
      + (8 / 27 : K) * z
      + (35 / 171 : K) := by linear_combination h15 / 513
  unfold allPositiveInertia12 at h12
  unfold allPositiveInertia18 at h18
  have hC12 : z ^ 4 * ((-25 / 297 : K) * z ^ 3
      + (1 / 22 : K) * z ^ 2 * v
      + (-4 / 297 : K) * z ^ 2
      + (-5 / 297 : K) * z
      + (27 / 22528 : K) * v ^ 4
      + (-1 / 704 : K) * v ^ 3
      + (1 / 1584 : K) * v ^ 2
      + (-109 / 8019 : K) * v
      + (866 / 216513 : K)) = ((1 / 57786758498304 : K) * z ^ 0) * allPositiveNonzeroSpinFirst z := by
    unfold allPositiveNonzeroSpinFirst
    linear_combination ((5359375 / 154519552 : K) * z ^ 6
      + (91875 / 8132608 : K) * z ^ 5 * v
      + (385247 / 9149184 : K) * z ^ 5
      + (1575 / 428032 : K) * z ^ 4 * v ^ 2
      + (-175 / 80256 : K) * z ^ 4 * v
      + (90865075 / 12516083712 : K) * z ^ 4
      + (27 / 22528 : K) * z ^ 3 * v ^ 3
      + (-3 / 2816 : K) * z ^ 3 * v ^ 2
      + (66677 / 36596736 : K) * z ^ 3 * v
      + (-5167391 / 370541952 : K) * z ^ 3
      + (105 / 428032 : K) * z ^ 2 * v ^ 2
      + (-35 / 240768 : K) * z ^ 2 * v
      + (18173015 / 37548251136 : K) * z ^ 2
      + (1225 / 24397824 : K) * z * v
      + (-1225 / 82342656 : K) * z
      + (42875 / 4172027904 : K)) * hRel
  rw [h12, mul_zero] at hC12
  have hZ12 : allPositiveNonzeroSpinFirst z = 0 :=
    (mul_eq_zero.mp hC12.symm).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 0 hz))
  have hC18 : z ^ 7 * ((154 / 765 : K) * z ^ 6
      + (-147 / 680 : K) * z ^ 5 * v
      + (12209 / 176715 : K) * z ^ 5
      + (77 / 1360 : K) * z ^ 4 * v ^ 2
      + (-162817 / 4948020 : K) * z ^ 4 * v
      + (3215752 / 33399135 : K) * z ^ 4
      + (1 / 21120 : K) * z ^ 3 * v ^ 3
      + (-1 / 23760 : K) * z ^ 3 * v ^ 2
      + (104701 / 681615 : K) * z ^ 3 * v
      + (-707066 / 386475705 : K) * z ^ 3
      + (603 / 2393600 : K) * z ^ 2 * v ^ 4
      + (-67 / 224400 : K) * z ^ 2 * v ^ 3
      + (-86951 / 2019600 : K) * z ^ 2 * v ^ 2
      + (17385091 / 1001974050 : K) * z ^ 2 * v
      + (119191466 / 13526649675 : K) * z ^ 2
      + (1 / 105600 : K) * z * v ^ 3
      + (-1 / 118800 : K) * z * v ^ 2
      + (1314293 / 27264600 : K) * z * v
      + (-6156341 / 1932378525 : K) * z
      + (69741 / 1225523200 : K) * v ^ 7
      + (-18081 / 153190400 : K) * v ^ 6
      + (2009 / 19148800 : K) * v ^ 5
      + (-2309 / 96940800 : K) * v ^ 4
      + (-11663 / 654350400 : K) * v ^ 3
      + (-436829 / 184036050 : K) * v ^ 2
      + (389951 / 29813840100 : K) * v
      + (14745688 / 40248684135 : K)) = ((1 / 2310643256826912935097139200 : K) * z ^ 0) * allPositiveNonzeroSpinSecond z := by
    unfold allPositiveNonzeroSpinSecond
    linear_combination ((329738896484375 / 6918698235592704 : K) * z ^ 12
      + (1884222265625 / 121380670799872 : K) * z ^ 11 * v
      + (-80320084864061 / 2048298819747840 : K) * z ^ 11
      + (32300953125 / 6388456357888 : K) * z ^ 10 * v ^ 2
      + (10189114383 / 181490237440 : K) * z ^ 10 * v
      + (180618713841467383 / 68650783242668605440 : K) * z ^ 10
      + (553730625 / 336234545152 : K) * z ^ 9 * v ^ 3
      + (-405424087 / 630439772160 : K) * z ^ 9 * v ^ 2
      + (251781521471471 / 49159171673948160 : K) * z ^ 9 * v
      + (5559172563841297 / 165912204399575040 : K) * z ^ 9
      + (9492525 / 17696555008 : K) * z ^ 8 * v ^ 4
      + (-5306447 / 13825433600 : K) * z ^ 8 * v ^ 3
      + (505579588363 / 359350670131200 : K) * z ^ 8 * v ^ 2
      + (-15774578728229 / 363842553507840 : K) * z ^ 8 * v
      + (427667159894584384673 / 55607134426561570406400 : K) * z ^ 8
      + (162729 / 931397632 : K) * z ^ 7 * v ^ 5
      + (-30135 / 116424704 : K) * z ^ 7 * v ^ 4
      + (1460874485 / 3026110906368 : K) * z ^ 7 * v ^ 3
      + (-4439256757 / 23211646156800 : K) * z ^ 7 * v ^ 2
      + (6931572808402133 / 9954732263974502400 : K) * z ^ 7 * v
      + (1078862552152996331 / 33597221390913945600 : K) * z ^ 7
      + (69741 / 1225523200 : K) * z ^ 6 * v ^ 6
      + (-7749 / 76595200 : K) * z ^ 6 * v ^ 5
      + (6479599 / 44241387520 : K) * z ^ 6 * v ^ 4
      + (-48366569 / 559930060800 : K) * z ^ 6 * v ^ 3
      + (8976830132639 / 58214808561254400 : K) * z ^ 6 * v ^ 2
      + (-237606841570927 / 98237489447116800 : K) * z ^ 6 * v
      + (-1889595436672690943 / 4596099886277027758080 : K) * z ^ 6
      + (54243 / 4656988160 : K) * z ^ 5 * v ^ 5
      + (-2009 / 116424704 : K) * z ^ 5 * v ^ 4
      + (292174897 / 9078332719104 : K) * z ^ 5 * v ^ 3
      + (-234236989 / 13926987694080 : K) * z ^ 5 * v ^ 2
      + (291664418898461 / 5972839358384701440 : K) * z ^ 5 * v
      + (-9850376041506973 / 20158332834548367360 : K) * z ^ 5
      + (42189 / 17696555008 : K) * z ^ 4 * v ^ 4
      + (-14063 / 4977156096 : K) * z ^ 4 * v ^ 3
      + (937678651 / 129366241247232 : K) * z ^ 4 * v ^ 2
      + (-1720138777 / 654916596314112 : K) * z ^ 4 * v
      + (5849599162180865 / 408542212113513578496 : K) * z ^ 4
      + (492205 / 1008703635456 : K) * z ^ 3 * v ^ 3
      + (-492205 / 1134791589888 : K) * z ^ 3 * v ^ 2
      + (147035907445 / 88486509013106688 : K) * z ^ 3 * v
      + (-203327938975 / 895925903757705216 : K) * z ^ 3
      + (17227175 / 172488321662976 : K) * z ^ 2 * v ^ 2
      + (-17227175 / 291074042806272 : K) * z ^ 2 * v
      + (8745840522475 / 22696789561861865472 : K) * z ^ 2
      + (602951125 / 29495503004368896 : K) * z * v
      + (-602951125 / 99547322639745024 : K) * z
      + (21103289375 / 5043731013747081216 : K)) * hRel
  rw [h18, mul_zero] at hC18
  have hZ18 : allPositiveNonzeroSpinSecond z = 0 :=
    (mul_eq_zero.mp hC18.symm).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 0 hz))
  exact allPositiveNonzeroSpin_false z hZ12 hZ18

end SaariVerification.TrueTripleEliminants
