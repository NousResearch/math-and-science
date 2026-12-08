import Lemmas.CubicBuckets
namespace E7Spin12Sp1InstantonComplex.CubicCert
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
abbrev Pick := List (U × G)
def picks (s : Bool) (b : ℕ) := (chosen s).filter (fun p => tagP p == b)
def pickG (g : G) (b : Fin 8) := (List.finRange 64).filter (fun i => tagP (i,g) == b.val)
def part (g : G) (b : Fin 8) := (List.finRange 8).map (fun h => (⟨8*h.val + ((b.val ^^^ ((pairs g).head!.1.1.val%8) ^^^ ((pairs g).head!.1.2.val%8)) % 8),by have h' := h.isLt; omega⟩ : U))
private theorem pickG_eq : ∀ g b, pickG g b = part g b := by decide +kernel
def fastPick (s : Bool) (b : Fin 8) := (List.finRange 69).flatMap (fun g => if !s || g.val < 66 then (part g b).map (fun i => (i,g)) else [])
private theorem pick_eq (s : Bool) (b : Fin 8) : fastPick s b = picks s b := by
  unfold fastPick picks chosen ids3
  simp only [←pickG_eq,pickG,List.filter_flatMap,List.filter_map]
  congr 1; funext g; by_cases h : (!s || decide (g.val < 66)) = true <;> simp [h,Function.comp_def]
def fastBlock (d s : Bool) (b : Fin 8) := (fastPick s b).map (liftRow d)
theorem fastBlock_eq (d s : Bool) (b : Fin 8) : fastBlock d s b = block d s b := by rw [fastBlock,pick_eq]; rfl
end E7Spin12Sp1InstantonComplex.CubicCert
