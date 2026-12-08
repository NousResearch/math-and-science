import Lemmas.FrameDeletion
namespace F4InstantonComplex
private theorem coord_sum {k ι} [Fintype ι] (f : ι → Form k) (p : IncTuple k) : (∑ i, f i) p = ∑ i, f i p := by
  change (PiLp.proj 2 (fun _ : IncTuple k => ℝ) p : Form k →L[ℝ] ℝ) _ = _; rw [map_sum]; rfl
theorem frame3_deletion (p q : IncTuple 3) : frame3 (formUnit q) p = ∑ b : Fin 3, ∑ a : Fin 3, if p.val a=q.val b then ((-1:ℝ)^a.val * (-1:ℝ)^b.val) * frame2 (formUnit (cut q b)) (cut p a) else 0 := by
  simp only [frame3,LinearMap.sum_apply,LinearMap.comp_apply,adjoint_wedge_column,map_sum,map_smul,coord_sum,PiLp.smul_apply,smul_eq_mul,wedge_rc]
  rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro b _
  rw [Finset.sum_eq_single (q.val b)]
  · simp only [ite_true]; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a _; split <;> ring
  · intro j _ hj; simp [Ne.symm hj]
  · simp
open FrameCert
noncomputable def tripleScale (p : IncTuple 3) := scale (p.val 0) * scale (p.val 1) * scale (p.val 2)
theorem cut_scale (p : IncTuple 3) (a : Fin 3) : tripleScale p = scale (p.val a)*pairScale (cut p a) := by fin_cases a <;> simp [tripleScale,pairScale,cut,Fin.succAbove] <;> ring
def ratFrame3 (p q : IncTuple 3) : ℚ := ∑ b : Fin 3, ∑ a : Fin 3, if p.val a=q.val b then ((-1:ℚ)^a.val * (-1:ℚ)^b.val) * ratFrame (cut p a) (cut q b) else 0
theorem frame3_rat_entry (p q : IncTuple 3) : tripleScale p * frame3 (formUnit q) p = (ratFrame3 p q : ℝ)*tripleScale q := by
  rw [frame3_deletion]; simp only [ratFrame3,Rat.cast_sum,Finset.mul_sum,Finset.sum_mul]; apply Finset.sum_congr rfl; intro b _; apply Finset.sum_congr rfl; intro a _
  by_cases e : p.val a = q.val b
  · simp only [ite_true,Rat.cast_mul,Rat.cast_pow,Rat.cast_neg,Rat.cast_one,cut_scale p a,cut_scale q b,e]
    linear_combination (scale (q.val b) * ((-1:ℝ)^a.val * (-1:ℝ)^b.val)) * frame2_rat_entry (cut p a) (cut q b)
  · simp [e]
end F4InstantonComplex
