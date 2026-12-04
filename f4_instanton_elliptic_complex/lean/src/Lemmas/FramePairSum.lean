import Lemmas.FrameTraceRational
import Lemmas.FrameCompactGram
namespace F4InstantonComplex
open FrameCert
abbrev PairCode := {v : Fin 26 × Fin 26 // v.1 < v.2}
def pairCodeEquiv : IncTuple 2 ≃ PairCode where
  toFun p := ⟨(p.val 0,p.val 1),p.property (by decide : (0:Fin 2) < 1)⟩
  invFun v := ⟨![v.val.1,v.val.2],Fin.strictMono_iff_lt_succ.mpr (by intro i; fin_cases i; exact v.property)⟩
  left_inv p := by apply Subtype.ext; funext i; fin_cases i <;> rfl
  right_inv v := by apply Subtype.ext; rfl
theorem sum_pairs {M : Type*} [AddCommMonoid M] (f : Fin 26 → Fin 26 → M) : (∑ p : IncTuple 2, f (p.val 0) (p.val 1)) = ∑ a : Fin 26, ∑ b : Fin 26, if a<b then f a b else 0 := by
  let g (v : Fin 26 × Fin 26) := f v.1 v.2
  calc
    _ = ∑ c : PairCode, g c.val := (pairCodeEquiv.sum_comp _)
    _ = ∑ v ∈ Finset.univ.filter (fun v : Fin 26 × Fin 26 => v.1<v.2), g v := (Finset.sum_subtype _ (by simp) _).symm
    _ = _ := by rw [Finset.sum_filter,Fintype.sum_prod_type]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem frame2_trace : LinearMap.trace ℝ (Form 2) frame2 = 12*52 := by
  rw [frame2_trace_rational]; simp only [fast_spec]
  rw [sum_pairs (fun a b => fast a b a b)]
  have t : (∑ a : Fin 26, ∑ b : Fin 26, if a<b then fast a b a b else 0) = (624 : ℚ) := by decide +kernel
  rw [t]; norm_num
end F4InstantonComplex
