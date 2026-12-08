import Lemmas.Q4FastRow
namespace E6Sp4InstantonComplex.Q4Replay
open ThreeRow
set_option maxRecDepth 8192
set_option maxHeartbeats 24000000
set_option Elab.async false
abbrev Q4FastDigit := Nat × Nat × Nat × Int
def q4FastSplit (p : Nat × Int) : Q4FastDigit := (p.1%42,p.1/42%42,p.1/1764,p.2)
private def slotWord (p : Q4FastDigit) : Nat := (p.2.2.2+7).toNat + 16*(p.1+64*(p.2.1+64*p.2.2.1))
private def cubeBits (g : G) (j : U) : Nat := (fast3 (j,g)).foldl (fun t p => slotWord (q4FastSplit p) + (t <<< 22)) 0
private def layerBits (g : G) : Nat := (List.finRange 42).foldr (fun j t => cubeBits g j + (t <<< 320)) 0
private def bank : List Nat := eval% List.ofFn layerBits
def q4FastBits (g : G) (j : U) := ((bank.getD g.val 0) >>> (320*j.val)) % 2^320
def q4FastDigit (n : Nat) : Q4FastDigit := ((n >>> 4)%64,(n >>> 10)%64,(n >>> 16)%64,((n%16 : Nat) : Int)-7)
def q4FastDecode : Nat → Nat → List Q4FastDigit
  | 0, _ => []
  | n+1, z => if z=0 then [] else q4FastDigit z :: q4FastDecode n (z >>> 22)
def q4FastSorted (p : Q4FastDigit) := decide (p.1 < p.2.1 ∧ p.2.1 < p.2.2.1)
def q4FastCubeOK (g : G) := ∀ j : U, let l := q4FastDecode 14 (q4FastBits g j); l = ((fast3 (j,g)).map q4FastSplit).reverse ∧ l.all q4FastSorted
attribute [local irreducible] fast3 q4FastBits q4FastDecode
/-- The packed bank decodes to the exact reversed cubic support (with signed coefficients), and each triple is strictly increasing. -/
theorem q4Fast_cube_ok (g : G) : q4FastCubeOK g := by
  fin_cases g <;> unfold q4FastCubeOK <;> decide +kernel
end E6Sp4InstantonComplex.Q4Replay
