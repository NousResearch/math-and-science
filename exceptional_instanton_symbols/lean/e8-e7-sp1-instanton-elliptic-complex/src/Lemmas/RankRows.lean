import Lemmas.SplitModel
namespace E8E7Sp1InstantonComplex.RankRows
abbrev U := Fin 112
abbrev G := Fin 136
def nG (e : Bool) := if e then 133 else 136
def gen (e : Bool) (g : Fin (nG e)) : G := ⟨g.val,by have := g.isLt; unfold nG at this; split at this <;> omega⟩
lemma base (e : Bool) : splitIdeal e 2 = Submodule.span ℂ (Set.range (fun g => splitForm (gen e g))) := by
  rw [splitIdeal]; congr 1; ext u; constructor
  · rintro ⟨g,hg,rfl⟩; refine ⟨⟨g.val,?_⟩,rfl⟩; cases e <;> simp_all [nG]
  · rintro ⟨g,rfl⟩; refine ⟨gen e g,?_,rfl⟩; cases e; exact Or.inl rfl; exact Or.inr g.isLt
private theorem expand {k : ℕ} (x : U → ℂ) (a : CF k) : cwedge k x a = ∑ i, x i • cwedge k (axis i) a := by
  ext t
  simp only [cwedge,LinearMap.coe_mk,AddHom.coe_mk,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro j _
  simp [axis,Pi.single_apply,ite_mul,mul_ite,mul_comm,mul_left_comm,mul_assoc]
theorem succ_rows {k : ℕ} {I : Type*} (e : Bool) (v : I → CF (k+2)) (hv : splitIdeal e (k+2) = Submodule.span ℂ (Set.range v)) : splitIdeal e (k+3) = Submodule.span ℂ (Set.range (fun p : U × I => cwedge (k+2) (axis p.1) (v p.2))) := by
  rw [splitIdeal,hv]; apply le_antisymm
  · apply Submodule.span_le.mpr; rintro _ ⟨x,u,hu,rfl⟩
    let S := Submodule.span ℂ (Set.range (fun p : U × I => cwedge (k+2) (axis p.1) (v p.2)))
    change u ∈ Submodule.span ℂ (Set.range v) at hu
    change u ∈ S.comap (cwedge (k+2) x)
    apply (Submodule.span_le.mpr ?_ : Submodule.span ℂ (Set.range v) ≤ S.comap (cwedge (k+2) x)) hu
    rintro _ ⟨i,rfl⟩; change cwedge (k+2) x (v i) ∈ S
    rw [expand]; apply Submodule.sum_mem; intro j _; exact S.smul_mem _ (Submodule.subset_span ⟨(j,i),rfl⟩)
  · apply Submodule.span_le.mpr; rintro _ ⟨⟨j,i⟩,rfl⟩; exact Submodule.subset_span ⟨axis j,v i,Submodule.subset_span ⟨i,rfl⟩,rfl⟩
noncomputable def cub (e d : Bool) : Matrix (IncTuple 3) (U × Fin (nG e)) ℂ := Matrix.of (fun t p => rowFilter (notDeleted d) (cwedge 2 (axis p.1) (splitForm (gen e p.2))) t)
noncomputable def quart (e d : Bool) : Matrix (IncTuple 4) (U × (U × Fin (nG e))) ℂ := Matrix.of (fun t p => rowFilter (notDeleted d) (cwedge 3 (axis p.1) (cwedge 2 (axis p.2.1) (splitForm (gen e p.2.2)))) t)
theorem cubic_rank (e d : Bool) : idealDim e 3 d = (cub e d).rank := by rw [idealDim,succ_rows e _ (base e),Submodule.map_span,← Set.range_comp,Matrix.rank_eq_finrank_span_cols]; rfl
theorem quartic_rank (e d : Bool) : idealDim e 4 d = (quart e d).rank := by rw [idealDim,succ_rows e _ (succ_rows e _ (base e)),Submodule.map_span,← Set.range_comp,Matrix.rank_eq_finrank_span_cols]; rfl
theorem e7_cubic_upper : idealDim true 3 false ≤ 14896 := by rw [cubic_rank]; exact (cub true false).rank_le_card_width.trans (by simp [Fintype.card_prod,nG])
end E8E7Sp1InstantonComplex.RankRows
