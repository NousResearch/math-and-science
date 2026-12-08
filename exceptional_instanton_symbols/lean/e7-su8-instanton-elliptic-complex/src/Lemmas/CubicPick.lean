import Lemmas.CubicBlocks
namespace E7Su8InstantonComplex.CubicCert
set_option maxHeartbeats 9000000
set_option maxRecDepth 8192
def members (k : ℕ) := (List.finRange 70).filter (fun i => label i.val == k)
def partTable : List (List U) := eval% (List.range 8).map members
def part (k : ℕ) : List U := partTable.getD k []
private theorem part_spec : ∀ k : Fin 8, part k = members k := by decide +kernel
def rootTag (g : G) := tagPair (pairs g).head!
private theorem pick_one (g : G) (b : Fin 8) : ((List.finRange 70).filter (fun i => tagP (i,g) == b.val)) = part (b.val ^^^ rootTag g) := by
  have h : ∀ g : G, rootTag g < 8 := by decide +kernel
  have h2 : ∀ x y : Fin 8, x.val ^^^ y.val < 8 := by decide
  rw [part_spec ⟨_,h2 b ⟨_,h g⟩⟩]; unfold members
  congr 1; funext i; apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq,tagP,rootTag]; constructor <;> intro H
  · rw [←H,Nat.xor_assoc,Nat.xor_self,Nat.xor_zero]
  · rw [H,Nat.xor_assoc,Nat.xor_self,Nat.xor_zero]
def fastPick (b : Fin 8) := (List.finRange 63).flatMap (fun g => (part (b.val ^^^ rootTag g)).map (fun i => (i,g)))
theorem pick_eq (b : Fin 8) : fastPick b = picks b := by
  unfold fastPick picks ids3; simp only [←pick_one,List.filter_flatMap,List.filter_map,Function.comp_def]
def fastBlock (d : Bool) (b : Fin 8) := (fastPick b).map (liftRow d)
theorem fastBlock_eq (d : Bool) (b : Fin 8) : fastBlock d b = block d b := by rw [fastBlock,pick_eq]; rfl
end E7Su8InstantonComplex.CubicCert
