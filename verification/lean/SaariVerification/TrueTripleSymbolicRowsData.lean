import SaariVerification.TrueTripleSymbolicArithmetic

namespace SaariVerification.TrueTripleCoefficientTable.Symbolic

noncomputable def oneNegative10 : Ring :=
  rational (16 / 945) * x ^ 2
  + rational (16 / 315) * x * p
  + rational (16 / 315) * x * p * omega
  + rational (-16 / 315) * x * q * omega
  + rational (8 / 7) * p ^ 2 * q
  + rational (-8 / 7) * p ^ 2 * q * omega
  + rational (-16 / 2835)

noncomputable def oneNegative12 : Ring :=
  rational (-25 / 8019) * x ^ 3
  + rational (-50 / 8019) * x ^ 3 * omega
  + rational (-8 / 297) * x ^ 2 * p
  + rational (8 / 297) * x ^ 2 * p * omega
  + rational (-8 / 297) * x ^ 2 * q
  + rational (-4 / 297) * x ^ 2 * q * omega
  + rational (2536 / 3274425) * x ^ 2
  + rational (824 / 14553) * x * p ^ 2
  + rational (412 / 14553) * x * p ^ 2 * omega
  + rational (-824 / 14553) * x * p * q
  + rational (-1648 / 14553) * x * p * q * omega
  + rational (5 / 2673) * x
  + rational (10 / 2673) * x * omega
  + rational (-2580 / 539) * p ^ 3 * q * omega
  + rational (8 / 891) * p
  + rational (-8 / 891) * p * omega
  + rational (6 / 11) * q ^ 4 * omega
  + rational (8 / 891) * q
  + rational (4 / 891) * q * omega
  + rational (-1 / 162) * spin ^ 2
  + rational (2972 / 1804275)

noncomputable def twoNegative10 : Ring :=
  rational (16 / 945) * x ^ 2
  + rational (16 / 945) * x ^ 2 * omega
  + rational (16 / 315) * x * p
  + rational (16 / 315) * x * q
  + rational (8 / 7) * p ^ 2 * q
  + rational (-8 / 7) * p ^ 2 * q * omega
  + rational (-16 / 2835)
  + rational (-16 / 2835) * omega

noncomputable def twoNegative12 : Ring :=
  rational (25 / 8019) * x ^ 3
  + rational (50 / 8019) * x ^ 3 * omega
  + rational (-16 / 297) * x ^ 2 * p
  + rational (-8 / 297) * x ^ 2 * p * omega
  + rational (8 / 297) * x ^ 2 * q
  + rational (4 / 297) * x ^ 2 * q * omega
  + rational (2536 / 3274425) * x ^ 2
  + rational (412 / 14553) * x * p ^ 2
  + rational (-412 / 14553) * x * p ^ 2 * omega
  + rational (824 / 14553) * x * p * q
  + rational (-824 / 14553) * x * p * q * omega
  + rational (-5 / 2673) * x
  + rational (-10 / 2673) * x * omega
  + rational (-2580 / 539) * p ^ 3 * q * omega
  + rational (16 / 891) * p
  + rational (8 / 891) * p * omega
  + rational (6 / 11) * q ^ 4 * omega
  + rational (-8 / 891) * q
  + rational (-4 / 891) * q * omega
  + rational (1 / 162) * spin ^ 2
  + rational (2972 / 1804275)

noncomputable def positiveZeroQ12 : Ring :=
  rational (-25 / 2673) * x ^ 3
  + rational (-50 / 2673) * x ^ 3 * omega
  + rational (5 / 891) * x
  + rational (10 / 891) * x * omega
  + rational (-1 / 54) * spin ^ 2
  + rational (4 / 729)

noncomputable def positiveZeroQ15 : Ring :=
  rational (10 / 567) * y * x ^ 2 * spin
  + rational (20 / 567) * y * x ^ 2 * spin * omega
  + rational (-2 / 567) * y * spin
  + rational (-4 / 567) * y * spin * omega

noncomputable def positiveZeroP12 : Ring :=
  rational (-25 / 2673) * x ^ 3
  + rational (-50 / 2673) * x ^ 3 * omega
  + rational (-1 / 66) * x ^ 2 * spin ^ 2
  + rational (4 / 891) * x ^ 2
  + rational (5 / 891) * x
  + rational (10 / 891) * x * omega
  + rational (27 / 22528) * spin ^ 8
  + rational (-1 / 704) * spin ^ 6
  + rational (1 / 1584) * spin ^ 4
  + rational (-109 / 8019) * spin ^ 2
  + rational (866 / 216513)

noncomputable def positiveZeroP15 : Ring :=
  rational (10 / 567) * y * x ^ 2 * spin
  + rational (20 / 567) * y * x ^ 2 * spin * omega
  + rational (38 / 2205) * y * x * spin ^ 3
  + rational (-304 / 59535) * y * x * spin
  + rational (-2 / 567) * y * spin
  + rational (-4 / 567) * y * spin * omega

noncomputable def positiveZeroP18 : Ring :=
  rational (-154 / 20655) * x ^ 6
  + rational (49 / 6120) * x ^ 5 * spin ^ 2
  + rational (49 / 3060) * x ^ 5 * spin ^ 2 * omega
  + rational (-12209 / 4771305) * x ^ 5
  + rational (-24418 / 4771305) * x ^ 5 * omega
  + rational (77 / 12240) * x ^ 4 * spin ^ 4
  + rational (-162817 / 44532180) * x ^ 4 * spin ^ 2
  + rational (3215752 / 300592215) * x ^ 4
  + rational (1 / 190080) * x ^ 3 * spin ^ 6
  + rational (1 / 95040) * x ^ 3 * spin ^ 6 * omega
  + rational (-1 / 213840) * x ^ 3 * spin ^ 4
  + rational (-1 / 106920) * x ^ 3 * spin ^ 4 * omega
  + rational (104701 / 6134535) * x ^ 3 * spin ^ 2
  + rational (209402 / 6134535) * x ^ 3 * spin ^ 2 * omega
  + rational (-707066 / 3478281345) * x ^ 3
  + rational (-1414132 / 3478281345) * x ^ 3 * omega
  + rational (-201 / 2393600) * x ^ 2 * spin ^ 8
  + rational (67 / 673200) * x ^ 2 * spin ^ 6
  + rational (86951 / 6058800) * x ^ 2 * spin ^ 4
  + rational (-17385091 / 3005922150) * x ^ 2 * spin ^ 2
  + rational (-119191466 / 40579949025) * x ^ 2
  + rational (-1 / 316800) * x * spin ^ 6
  + rational (-1 / 158400) * x * spin ^ 6 * omega
  + rational (1 / 356400) * x * spin ^ 4
  + rational (1 / 178200) * x * spin ^ 4 * omega
  + rational (-1314293 / 81793800) * x * spin ^ 2
  + rational (-1314293 / 40896900) * x * spin ^ 2 * omega
  + rational (6156341 / 5797135575) * x
  + rational (12312682 / 5797135575) * x * omega
  + rational (69741 / 1225523200) * spin ^ 14
  + rational (-18081 / 153190400) * spin ^ 12
  + rational (2009 / 19148800) * spin ^ 10
  + rational (-2309 / 96940800) * spin ^ 8
  + rational (-11663 / 654350400) * spin ^ 6
  + rational (-436829 / 184036050) * spin ^ 4
  + rational (389951 / 29813840100) * spin ^ 2
  + rational (14745688 / 40248684135)

noncomputable def negativeZeroQ12 : Ring :=
  rational (25 / 2673) * x ^ 3
  + rational (50 / 2673) * x ^ 3 * omega
  + rational (-5 / 891) * x
  + rational (-10 / 891) * x * omega
  + rational (1 / 54) * spin ^ 2
  + rational (4 / 729)

noncomputable def negativeZeroQ15 : Ring :=
  rational (-10 / 567) * y * x ^ 2 * spin
  + rational (-20 / 567) * y * x ^ 2 * spin * omega
  + rational (2 / 567) * y * spin
  + rational (4 / 567) * y * spin * omega

noncomputable def negativeZeroP12 : Ring :=
  rational (25 / 2673) * x ^ 3
  + rational (50 / 2673) * x ^ 3 * omega
  + rational (1 / 66) * x ^ 2 * spin ^ 2
  + rational (4 / 891) * x ^ 2
  + rational (-5 / 891) * x
  + rational (-10 / 891) * x * omega
  + rational (27 / 22528) * spin ^ 8
  + rational (1 / 704) * spin ^ 6
  + rational (1 / 1584) * spin ^ 4
  + rational (109 / 8019) * spin ^ 2
  + rational (866 / 216513)

noncomputable def negativeZeroP15 : Ring :=
  rational (-10 / 567) * y * x ^ 2 * spin
  + rational (-20 / 567) * y * x ^ 2 * spin * omega
  + rational (-38 / 2205) * y * x * spin ^ 3
  + rational (-304 / 59535) * y * x * spin
  + rational (2 / 567) * y * spin
  + rational (4 / 567) * y * spin * omega

noncomputable def negativeZeroP18 : Ring :=
  rational (154 / 20655) * x ^ 6
  + rational (-49 / 6120) * x ^ 5 * spin ^ 2
  + rational (-49 / 3060) * x ^ 5 * spin ^ 2 * omega
  + rational (-12209 / 4771305) * x ^ 5
  + rational (-24418 / 4771305) * x ^ 5 * omega
  + rational (-77 / 12240) * x ^ 4 * spin ^ 4
  + rational (-162817 / 44532180) * x ^ 4 * spin ^ 2
  + rational (-3215752 / 300592215) * x ^ 4
  + rational (-1 / 190080) * x ^ 3 * spin ^ 6
  + rational (-1 / 95040) * x ^ 3 * spin ^ 6 * omega
  + rational (-1 / 213840) * x ^ 3 * spin ^ 4
  + rational (-1 / 106920) * x ^ 3 * spin ^ 4 * omega
  + rational (-104701 / 6134535) * x ^ 3 * spin ^ 2
  + rational (-209402 / 6134535) * x ^ 3 * spin ^ 2 * omega
  + rational (-707066 / 3478281345) * x ^ 3
  + rational (-1414132 / 3478281345) * x ^ 3 * omega
  + rational (201 / 2393600) * x ^ 2 * spin ^ 8
  + rational (67 / 673200) * x ^ 2 * spin ^ 6
  + rational (-86951 / 6058800) * x ^ 2 * spin ^ 4
  + rational (-17385091 / 3005922150) * x ^ 2 * spin ^ 2
  + rational (119191466 / 40579949025) * x ^ 2
  + rational (1 / 316800) * x * spin ^ 6
  + rational (1 / 158400) * x * spin ^ 6 * omega
  + rational (1 / 356400) * x * spin ^ 4
  + rational (1 / 178200) * x * spin ^ 4 * omega
  + rational (1314293 / 81793800) * x * spin ^ 2
  + rational (1314293 / 40896900) * x * spin ^ 2 * omega
  + rational (6156341 / 5797135575) * x
  + rational (12312682 / 5797135575) * x * omega
  + rational (69741 / 1225523200) * spin ^ 14
  + rational (18081 / 153190400) * spin ^ 12
  + rational (2009 / 19148800) * spin ^ 10
  + rational (2309 / 96940800) * spin ^ 8
  + rational (-11663 / 654350400) * spin ^ 6
  + rational (436829 / 184036050) * spin ^ 4
  + rational (389951 / 29813840100) * spin ^ 2
  + rational (-14745688 / 40248684135)

end SaariVerification.TrueTripleCoefficientTable.Symbolic
