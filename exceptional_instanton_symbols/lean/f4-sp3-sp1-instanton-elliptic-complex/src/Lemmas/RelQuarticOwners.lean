import Lemmas.RelQuarticWitness
namespace F4Sp3Sp1InstantonComplex.RelQ
open C3Sparse
private def makeOwners (fs : Array Nat) : Array Nat := Id.run do
  let mut out := Array.replicate 8036 9072
  for i in [:fs.size] do
    let some (j,c) := (dec 112 fs[i]!).getLast? | continue
    if c ≠ 0 && out[j]! == 9072 then out := out.set! j i
  return out
open Lean in
elab "quarticOwners%" : term => do
  let o := makeOwners ((generate 9072)[3]!)
  return toExpr (mkLUT o 16 0 o.size)
noncomputable def ownersTab : LUT := quarticOwners%
noncomputable abbrev owner (j : ℕ) := ownersTab.atN j
noncomputable def ownerOK (j : ℕ) : Bool := let l := fRow (owner j); decide (owner j < 9072) && l.getLast?.any (fun p => p.1 == j && p.2 != 0) && l.dropLast.all (fun p => decide (p.1 < j))
def OwnerSpan (a b : ℕ) := ∀ j : ℕ, a ≤ j → j < b → ownerOK j = true
theorem mergeOwner {a b c} (x : OwnerSpan a b) (y : OwnerSpan b c) : OwnerSpan a c := by intro j h k; by_cases e : j < b; exact x _ h e; exact y _ (by omega) k
noncomputable def oBlock (a b : ℕ) := (List.range' a (b-a)).all ownerOK
theorem blockOwner (a b) (h : oBlock a b) : OwnerSpan a b := by
  intro j hj hk; apply List.all_eq_true.mp h; exact List.mem_range'.mpr ⟨j-a,by omega,by omega⟩
set_option Elab.async false
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
theorem ownersFirst : OwnerSpan 0 64 := blockOwner _ _ (by decide +kernel)
end F4Sp3Sp1InstantonComplex.RelQ
