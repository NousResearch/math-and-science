import Lemmas.FrameSquareCert
import Lemmas.FrameSquareTransfer
namespace F4InstantonComplex
open FrameCert
namespace FrameCert
theorem pair_mem (v : IJ) : v ∈ allPairs ↔ v.1 < v.2 := by rcases v with ⟨i,j⟩; simp [allPairs,List.mem_flatMap,List.mem_finRange]
theorem gb_mem (v : IJ) (h) : v ∈ gb h ↔ v.1 < v.2 ∧ ijGrade v = h := by simp [gb,pair_mem]
theorem gb_nodup (h) : (gb h).Nodup := List.Nodup.filter _ (show allPairs.Nodup by decide +kernel)
def code (p : IncTuple 2) : IJ := (p.val 0,p.val 1)
theorem code_inc (p : IncTuple 2) : (code p).1 < (code p).2 := p.property (by decide : (0:Fin 2) < 1)
theorem code_grade (p) : ijGrade (code p) = grade p := (grade_pair p).symm
theorem code_coeff (p q) : coeff (code p) (code q) = ratFrame p q := (fast_spec p q).symm
theorem gb_sum (h : ℕ) (f : IJ → ℚ) : ((gb h).map f).sum = ∑ r : IncTuple 2, if grade r=h then f (code r) else 0 := by
  rw [← List.sum_toFinset f (gb_nodup h)]
  have t : (gb h).toFinset = Finset.univ.filter (fun v : IJ => v.1<v.2 ∧ ijGrade v=h) := by ext v; simp [gb_mem]
  rw [t,Finset.sum_filter,Fintype.sum_prod_type]; simp only [← code_grade,code]
  rw [sum_pairs (fun a b => if ijGrade (a,b)=h then f (a,b) else 0)]
  apply Finset.sum_congr rfl; intro a _; apply Finset.sum_congr rfl; intro b _; split_ifs <;> simp_all
private theorem grade_lt (p : IncTuple 2) : grade p < 32 := by rw [grade_pair]; apply Nat.xor_lt_two_pow (n:=5) <;> unfold deg <;> split <;> omega
end FrameCert
theorem frame2_square : frame2.comp frame2 = (12 : ℝ) • frame2 := by
  apply frame2_square_of_cert; intro p q
  by_cases e : grade p = grade q
  · let h : Fin 32 := ⟨grade p,grade_lt p⟩
    have hp : code p ∈ gb h.val := (gb_mem ..).mpr ⟨code_inc p,code_grade p⟩
    have hq : code q ∈ gb h.val := (gb_mem ..).mpr ⟨code_inc q,(code_grade q).trans e.symm⟩
    have b := List.all_eq_true.mp (List.all_eq_true.mp (squareOK_all h) (code p) hp) (code q) hq
    have H := of_decide_eq_true b
    rw [gb_sum,code_coeff] at H
    rw [← H]; apply Finset.sum_congr rfl; intro r _; by_cases d : grade r = h.val
    · simp [d,code_coeff]
    · have n : grade p ≠ grade r := Ne.symm d; simp [d,rat_cross p r n]
  · rw [rat_cross p q e,mul_zero]; apply Finset.sum_eq_zero; intro r _
    by_cases d : grade p = grade r
    · rw [rat_cross r q (d ▸ e),mul_zero]
    · rw [rat_cross p r d,zero_mul]
end F4InstantonComplex
