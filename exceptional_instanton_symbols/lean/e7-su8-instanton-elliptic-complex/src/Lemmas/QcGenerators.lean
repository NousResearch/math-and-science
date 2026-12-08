import Lemmas.QcSigned
import Lemmas.Axis
namespace E7Su8InstantonComplex
def qcMove8 (q : Bool) (u : Fin 8) : Fin 8 := if q then ![0,1,2,3,4,5,7,6] u else ![6,0,1,2,3,4,5,7] u
noncomputable def qcPerm8 (q : Bool) : Equiv.Perm (Fin 8) := Equiv.ofBijective (qcMove8 q) (Finite.injective_iff_bijective.mp (by revert q; change ∀ (q : Bool) (a b : Fin 8), qcMove8 q a = qcMove8 q b → a=b; decide +kernel))
theorem qc_move_weight : ∀ (q : Bool) (i : Fin 70) (u : Fin 8), qcVar (AxisMove q i) u = qcVar i (qcPerm8 q u) := by decide +kernel
lemma qc_full_preserve (q : Bool) : C4a.map (AxisPull (AxisLin q) 4).toLinearMap = C4a := by rw [C4a,AxisPullSucc,C3a,AxisPullSucc,AxisBase q (AxisAction q)]
theorem qc_generator_rank (q : Bool) (w : QcWeight) : Module.finrank ℂ (qcBlock false (w ∘ qcPerm8 q)) = Module.finrank ℂ (qcBlock false w) := qc_signed_transport false (AxisMove q) (AxisMoveInj q) (fun i => (AxisSign q i:ℂ)) (AxisLin q) (AxisLinCb q) (qcPerm8 q) (qc_move_weight q) (qc_full_preserve q) w
end E7Su8InstantonComplex
