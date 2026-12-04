import Lemmas.FrameIntegerTriple
namespace F4InstantonComplex
open FrameCert
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem triple_table (h : Fin 32) : zblock h.val = if h.val=0 then 4224 else if h.val<8 then 6144 else 8640 := by fin_cases h <;> decide +kernel
theorem frame_traces : LinearMap.trace ℝ (Form 2) frame2 = 12*52 ∧ LinearMap.trace ℝ (Form 3) ((32 : ℝ) • frame3 - frame3.comp frame3) = 192*1326 := by
  refine ⟨frame2_trace, ?_⟩
  rw [trace3_blocks]; simp only [zblock_eq,triple_table]
  have t : (∑ h : Fin 32, ((if h.val=0 then 4224 else if h.val<8 then 6144 else 8640 : ℤ) : ℚ)) = 254592 := by decide +kernel
  rw [t]; norm_num
end F4InstantonComplex
