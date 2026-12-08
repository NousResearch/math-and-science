import Lemmas.WeightInj
namespace E6Su6Sp1InstantonComplex
noncomputable section
private def piece {k : ℕ} (w : ℤ) : CF k →ₗ[ℂ] CF k where
  toFun a t := if (∑ j,wt (t.val j))=w then a t else 0
  map_add' a b := by ext t; by_cases h : (∑ j,wt (t.val j))=w <;> simp [h]
  map_smul' c a := by ext t; by_cases h : (∑ j,wt (t.val j))=w <;> simp [h]
private theorem piece_single {k : ℕ} (a : CF k) (w : ℤ) (i : Fin 40) : piece w (cwedge (Pi.single i (1:ℂ)) a) = cwedge (Pi.single i (1:ℂ)) (piece (w-wt i) a) := by
  ext t
  simp only [piece,cwedge,LinearMap.coe_mk,AddHom.coe_mk]
  conv_lhs => arg 3; rw [← Finset.sum_const_zero (s:=Finset.univ (α:=Fin (k+1))) (M:=ℂ)]
  rw [← Finset.sum_ite_irrel]
  apply Finset.sum_congr rfl; intro j _
  have he := Fin.sum_univ_succAbove (fun l => wt (t.val l)) j
  by_cases h : t.val j = i
  · have hh : (∑ j,wt (t.val j))=w ↔ (∑ l,wt ((t.val ∘ j.succAbove) l))=w-wt i := by simp only [Function.comp_apply]; rw [h] at he; omega
    simp only [hh,mul_ite,mul_zero]
  · simp [Pi.single_eq_of_ne h]
private theorem cwedge_expand {k : ℕ} (x : Fin 40 → ℂ) (a : CF k) : cwedge x a = ∑ i, x i • cwedge (Pi.single i (1:ℂ)) a := by
  ext t
  simp only [cwedge,LinearMap.coe_mk,AddHom.coe_mk,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  simp [Pi.single_apply,ite_mul,mul_ite,mul_comm,mul_left_comm,mul_assoc]
theorem graded_succ {k : ℕ} (S : Submodule ℂ (CF k)) (hg : Graded S) : Graded (csucc S) := by
  intro a ha w
  change piece w a ∈ csucc S
  suffices hh : csucc S ≤ (csucc S).comap (piece w) from hh ha
  apply iSup_le
  intro x
  rintro _ ⟨v,hv,rfl⟩
  change piece w (cwedge x v) ∈ csucc S
  rw [cwedge_expand,map_sum]
  apply Submodule.sum_mem
  intro i hi
  rw [map_smul,piece_single]
  exact Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem (Pi.single i (1:ℂ)) (Submodule.mem_map_of_mem (hg v hv _)))
private def genWeight (g : Fin 38) : ℤ :=
  ([0,0,0,0,0,-1,-3,-7,-15,-31,-2,-6,-14,-30,-4,-12,-28,-8,-24,-16,1,3,7,15,31,2,6,14,30,4,12,28,8,24,16,0,191,-191] : List ℤ).getD g.val 0
set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem weight_support : ∀ (g : Fin 38) (i j : Fin 40), i < j → splitEntry g i j = 0 ∨ wt i + wt j = genWeight g := by decide +kernel
private theorem generator_piece (g : Fin 38) (w : ℤ) : piece w (splitForm g) ∈ C2a := by
  have heq : piece w (splitForm g) = if genWeight g = w then splitForm g else 0 := by
    funext t
    have H := weight_support g (t.val 0) (t.val 1) (t.property (by decide : (0 : Fin 2) < 1))
    rcases H with h|h <;> by_cases hw : genWeight g = w <;> simp [piece, Fin.sum_univ_two, hw, splitForm, h]
  rw [heq]; split_ifs
  · exact Submodule.subset_span ⟨g,rfl⟩
  · exact C2a.zero_mem
theorem split_grading : Function.Injective wt ∧ Graded C2a ∧ Graded C3a ∧ Graded C4a := by
  have g : Graded C2a := by
    intro a ha w
    suffices h : C2a ≤ C2a.comap (piece w) from h ha
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩; exact generator_piece j w
  exact ⟨weights_injective,g,graded_succ C2a g,graded_succ C3a (graded_succ C2a g)⟩
end
end E6Su6Sp1InstantonComplex
