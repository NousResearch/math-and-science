import Lemmas.QuarticWeylAction
namespace E7Spin12Sp1InstantonComplex.QuarticWeyl
open AxisExterior AxisDelete
def flipNeg (q : Fin 6) (u : Fin 7) := if q.val=0 then u.val=6 else u.val=0 ∨ u.val=q.val
instance (q u) : Decidable (flipNeg q u) := by unfold flipNeg; infer_instance
def flipA (q : Fin 6) : Weight →+ Weight where
  toFun w u := if flipNeg q u then -w u else w u
  map_zero' := by funext u; split <;> simp
  map_add' x y := by funext u; by_cases h : flipNeg q u <;> simp [h,add_comm]
private theorem flip_letter : ∀ (q : Fin 6) (i : Fin 64) (u : Fin 7), vecWt (AxisTable.flip q i) u = flipA q (vecWt i) u := by decide +kernel
theorem flip_rank (q : Fin 6) (w : Weight) : Module.finrank ℂ (qBlock false (flipA q w)) = Module.finrank ℂ (qBlock false w) := by
  obtain ⟨p,hp,hg⟩ := axis_translate q
  apply rank_step false w p (pLin p) (fun _ => 1) (fun i => (pLin_cb p i).trans (one_smul ℂ _).symm) (axis_base_stable p hg) (flipA q)
  · intro x y he; funext u; have H := congrFun he u; by_cases h : flipNeg q u <;> simpa [flipA,h] using H
  · intro i; funext u; rw [hp i]; exact flip_letter q i u
  · simp
end E7Spin12Sp1InstantonComplex.QuarticWeyl
