import Lemmas.Split
namespace E6Sp4InstantonComplex
noncomputable section
private def Grad (w : Fin 42 → ℤ) {k : ℕ} (S : Submodule ℂ (CF k)) := ∀ a ∈ S, ∀ n : ℤ, (fun t : IncTuple k => if (∑ j, w (t.val j))=n then a t else 0) ∈ S
private def Piece (w : Fin 42 → ℤ) {k : ℕ} (n : ℤ) : CF k →ₗ[ℂ] CF k where
  toFun a t := if (∑ j,w (t.val j))=n then a t else 0
  map_add' a b := by ext t; by_cases h : (∑ j,w (t.val j))=n <;> simp [h]
  map_smul' c a := by ext t; by_cases h : (∑ j,w (t.val j))=n <;> simp [h]
private theorem piece_single (w : Fin 42 → ℤ) {k : ℕ} (a : CF k) (n : ℤ) (i : Fin 42) : Piece w n (cwedge (Pi.single i (1:ℂ)) a) = cwedge (Pi.single i (1:ℂ)) (Piece w (n-w i) a) := by
  ext t
  simp only [Piece,cwedge,LinearMap.coe_mk,AddHom.coe_mk]
  conv_lhs => arg 3; rw [← Finset.sum_const_zero (s:=Finset.univ (α:=Fin (k+1))) (M:=ℂ)]
  rw [← Finset.sum_ite_irrel]
  apply Finset.sum_congr rfl; intro j _
  have he := Fin.sum_univ_succAbove (fun l => w (t.val l)) j
  by_cases h : t.val j = i
  · have hh : (∑ j,w (t.val j))=n ↔ (∑ l,w ((t.val ∘ j.succAbove) l))=n-w i := by simp only [Function.comp_apply]; rw [h] at he; omega
    simp only [hh,mul_ite,mul_zero]
  · simp [Pi.single_eq_of_ne h]
private theorem expandW {k : ℕ} (x : CV) (a : CF k) : cwedge x a = ∑ i, x i • cwedge (Pi.single i (1:ℂ)) a := by
  ext t
  simp only [cwedge,LinearMap.coe_mk,AddHom.coe_mk,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro j hj
  simp [Pi.single_apply,ite_mul,mul_ite,mul_comm,mul_left_comm,mul_assoc]
private theorem grad_succ (w : Fin 42 → ℤ) {k : ℕ} (S : Submodule ℂ (CF k)) (hg : Grad w S) : Grad w (csucc S) := by
  intro a ha n
  change Piece w n a ∈ csucc S
  suffices hh : csucc S ≤ (csucc S).comap (Piece w n) from hh ha
  apply iSup_le; intro x
  rintro _ ⟨v,hv,rfl⟩
  change Piece w n (cwedge x v) ∈ csucc S
  rw [expandW,map_sum]
  apply Submodule.sum_mem; intro i hi
  rw [map_smul,piece_single]
  exact Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem (Pi.single i (1:ℂ)) (Submodule.mem_map_of_mem (hg v hv _)))
private theorem gen_piece (w : Fin 42 → ℤ) (g : Fin 36) (n d : ℤ) (H : ∀ i j, splitEntry g i j = 0 ∨ w i + w j = d) : Piece w n (splitForm g) ∈ C2a := by
  have heq : Piece w n (splitForm g) = if d = n then splitForm g else 0 := by
    funext t
    rcases H (t.val 0) (t.val 1) with h|h <;> by_cases hw : d = n <;> simp [Piece, Fin.sum_univ_two, hw, splitForm, h]
  rw [heq]; split_ifs
  · exact Submodule.subset_span ⟨g,rfl⟩
  · exact C2a.zero_mem
theorem torus_graded_exterior (w : Fin 42 → ℤ) (h : ∀ g, ∃ d : ℤ, ∀ i j, splitEntry g i j = 0 ∨ w i + w j = d) : let G := fun {k : ℕ} (S : Submodule ℂ (CF k)) => ∀ a ∈ S, ∀ n : ℤ, (fun t : IncTuple k => if (∑ j, w (t.val j))=n then a t else 0) ∈ S; G C2a ∧ G C3a ∧ G C4a := by
  have g : Grad w C2a := by
    intro a ha n
    suffices h' : C2a ≤ C2a.comap (Piece w n) from h' ha
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩; obtain ⟨d,hd⟩ := h j; exact gen_piece w j n d hd
  exact ⟨g,grad_succ w C2a g,grad_succ w C3a (grad_succ w C2a g)⟩
end
end E6Sp4InstantonComplex
