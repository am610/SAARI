import Lean

namespace SaariVerification

open Lean Elab Term

private def hexadecimalDigit (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (10 + c.toNat - 'a'.toNat)
  else none

/-- Parse a large certificate literal in bounded hexadecimal chunks.
Balanced shifts avoid repeatedly multiplying the full integer by sixteen. -/
private def parseWitnessHex (s : String) : Option Nat := do
  let blockDigits := 256
  let pad := (blockDigits - s.length % blockDigits) % blockDigits
  let mut digits := pad
  let mut accumulator := 0
  let mut blocks : Array Nat := #[]
  for c in s.toList do
    let d ← hexadecimalDigit c
    accumulator := 16 * accumulator + d
    digits := digits + 1
    if digits = blockDigits then
      blocks := blocks.push accumulator
      digits := 0
      accumulator := 0
  blocks := blocks.reverse
  let mut width := 4 * blockDigits
  while 1 < blocks.size do
    let mut next : Array Nat := #[]
    for i in [:((blocks.size + 1) / 2)] do
      let low := blocks[2 * i]?.getD 0
      let high := blocks[2 * i + 1]?.getD 0
      next := next.push (low + (high <<< width))
    width := 2 * width
    blocks := next
  return blocks[0]?.getD 0

/-- Certificate literals elaborate to ordinary kernel integer numerals. -/
elab "packedInt% " s:str : term => do
  let some n := parseWitnessHex s.getString
    | throwErrorAt s "invalid hexadecimal witness literal"
  return mkApp (mkConst ``Int.ofNat) (mkRawNatLit n)

end SaariVerification
