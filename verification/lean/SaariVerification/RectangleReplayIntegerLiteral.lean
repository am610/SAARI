import Lean

open Lean Elab Term

private def hexDigit (b : UInt8) : Nat :=
  let n := b.toNat
  if n ≤ 57 then n - 48 else n - 87

/-- Construct a witness numeral by combining blocks of hexadecimal digits.
The equalities that use the resulting numeral are checked by the kernel. -/
private partial def decodeHex (bytes : ByteArray) (start stop : Nat) : Nat :=
  if stop - start ≤ 16 then
    (List.range (stop - start)).foldl (fun n i => 16 * n + hexDigit bytes[start + i]!) 0
  else
    let mid := (start + stop) / 2
    (decodeHex bytes start mid <<< (4 * (stop - mid))) + decodeHex bytes mid stop

syntax "replayHex% " str : term

elab_rules : term
  | `(replayHex% $s:str) => do
    let bytes := s.getString.toUTF8
    unless bytes.data.all (fun b => (48 ≤ b && b ≤ 57) || (97 ≤ b && b ≤ 102)) do
      throwErrorAt s "expected a lowercase hexadecimal integer"
    return toExpr (Int.ofNat (decodeHex bytes 0 bytes.size))
