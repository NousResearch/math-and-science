import Lemmas.DiagonalCertificates
import Lemmas.DiagonalBlockConsequences
namespace F4InstantonComplex
noncomputable section
private def dsL (s t : ℝ) (h : Fin 32) := if h.val<16 then s+t else if h.val<24 then -s+t else -2*t
private def dsA (s t : ℝ) (h : Fin 32) := let q := s^2+3*t^2; if h.val<8 then 216*q else 432*q-162*(dsL s t h)^2
private def dsB (s t : ℝ) (h : Fin 32) := let q := s^2+3*t^2; if h.val<8 then 504*q else 336*q+126*(dsL s t h)^2
private theorem ds_roots (s t : ℝ) (h : Fin 32) : dsA s t h/576 ∈ diagCandidates s t ∧ dsB s t h/576 ∈ diagCandidates s t := by
  have hl : dsL s t h=s+t ∨ dsL s t h= -s+t ∨ dsL s t h= -2*t := by unfold dsL; split_ifs <;> tauto
  unfold dsA dsB diagCandidates; dsimp only [Set.mem_ofPred_eq]; by_cases lo : h.val<8
  · simp only [lo,ite_true]; exact ⟨Or.inl (by ring),Or.inr (Or.inl (by ring))⟩
  · simp only [lo,ite_false]; exact ⟨Or.inr (Or.inr ⟨_,hl,Or.inl (by ring)⟩),Or.inr (Or.inr ⟨_,hl,Or.inr (by ring)⟩)⟩
private theorem ds_prod (s t : ℝ) (h : Fin 32) (hn : diagV s t ≠ 0) : dsA s t h * dsB s t h ≠ 0 := by
  have hq : 0 < s^2+3*t^2 := by rw [← (diag_invariants s t).1]; exact sq_pos_of_pos (norm_pos_iff.mpr hn)
  have hl : 3*(dsL s t h)^2 ≤ 4*(s^2+3*t^2) := by unfold dsL; split_ifs <;> nlinarith [sq_nonneg (s-3*t),sq_nonneg (s+3*t),sq_nonneg s]
  have ha : 0 < dsA s t h := by unfold dsA; dsimp only; split <;> linarith
  have hb : 0 < dsB s t h := by unfold dsB; dsimp only; split <;> nlinarith [sq_nonneg (dsL s t h)]
  exact (mul_pos ha hb).ne'
theorem certificate_local_consequences (s t : ℝ) (h : Fin 32) (hc : blockTest s t h) :
  (diagV s t ≠ 0 → Module.finrank ℝ (LinearMap.range (Matrix.toLin' (blockMat h (pencil s t)))) = if h.val=0 then 0 else 8) ∧
  (∀ (μ : ℝ) (v : blockIx 2 h → ℝ), v ≠ 0 → μ ≠ 0 → (blockMat h (pencil s t)).mulVec v = (576*μ) • v → μ ∈ diagCandidates s t) := by
  classical
  let C := blockMat h (pencil s t); let a := dsA s t h; let b := dsB s t h
  change (if h.val=0 then C=0 else C*(C*((a+b) • 1-C))=(a*b) • C ∧ (C*((a+b) • 1-C)).trace=8*a*b) at hc
  change (_ → Module.finrank ℝ (LinearMap.range (Matrix.toLin' C)) = _) ∧ ∀ μ v, _ → _ → C.mulVec v = _ → _
  by_cases z : h.val=0
  · simp only [z,ite_true] at hc ⊢; rw [hc]; constructor
    · intro _; simp
    · intro μ v hv hμ he; simp only [Matrix.zero_mulVec] at he; exact False.elim ((smul_ne_zero (mul_ne_zero (by norm_num) hμ) hv) he.symm)
  · simp only [z,ite_false] at hc ⊢; constructor
    · intro hn; exact block_trace_rank C a b (ds_prod s t h hn) hc.1 hc.2
    · intro μ v hv hμ he; rcases block_cubic_value C a b _ hc.1 v hv he (mul_ne_zero (by norm_num) hμ) with ha | hb
      · rw [show μ=a/576 by linarith]; exact (ds_roots s t h).1
      · rw [show μ=b/576 by linarith]; exact (ds_roots s t h).2
end
end F4InstantonComplex
