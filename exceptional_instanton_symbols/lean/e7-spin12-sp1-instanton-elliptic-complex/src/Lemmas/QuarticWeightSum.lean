import Lemmas.QuarticColumnWeight
import Lemmas.QuarticOrbitSpan
namespace E7Spin12Sp1InstantonComplex
private theorem supp (d : Bool) (w : Weight) {v : CF 4} (hv : v ∈ qBlock d w) (t : IncTuple 4) (hn : quartic_row_wt t ≠ w) : v t = 0 := by
  let P := (LinearMap.proj (R:=ℂ) (φ:=fun _ : IncTuple 4 => ℂ) t).ker
  have hP : qBlock d w ≤ P := by
    apply Submodule.span_le.mpr; rintro _ ⟨p,hp,rfl⟩
    change qCol d p t = 0; by_contra he; exact hn ((quartic_column_weight d p t he).trans hp)
  exact hP hv
private theorem sup_rank (d : Bool) (s : Finset Weight) : Module.finrank ℂ ↥(s.sup (qBlock d)) = ∑ w ∈ s, Module.finrank ℂ (qBlock d w) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert w s hw ih =>
    rw [Finset.sup_insert,Finset.sum_insert hw]
    have hdis : Disjoint (qBlock d w) (s.sup (qBlock d)) := by
      apply Submodule.disjoint_def.mpr; intro v hv₁ hv₂; funext t; by_cases h : quartic_row_wt t = w
      · let P := (LinearMap.proj (R:=ℂ) (φ:=fun _ : IncTuple 4 => ℂ) t).ker
        have hs : s.sup (qBlock d) ≤ P := Finset.sup_le (by intro a ha u hu; exact supp d a hu t (by rintro e; exact hw ((e.symm.trans h) ▸ ha)))
        exact hs hv₂
      · exact supp d w hv₁ t h
    have H := Submodule.finrank_sup_add_finrank_inf_eq (qBlock d w) (s.sup (qBlock d)); rw [hdis.eq_bot,finrank_bot,Nat.add_zero,ih] at H; exact H
private theorem join' (d : Bool) (s : Finset Weight) (hs : ∀ p : QIx, srcWt p ∈ s) : s.sup (qBlock d) = qSpace d := by
  rw [quartic_coord_span]; apply le_antisymm
  · apply Finset.sup_le; intro w _; exact Submodule.span_mono (Set.image_subset_range _ _)
  · apply Submodule.span_le.mpr; rintro _ ⟨p,rfl⟩
    apply Finset.le_sup (f:=qBlock d) (hs p)
    exact Submodule.subset_span ⟨p,rfl,rfl⟩
private theorem in_image {α β} [Fintype α] [DecidableEq β] (f : α → β) (a : α) : f a ∈ Finset.univ.image f := Finset.mem_image_of_mem f (Finset.mem_univ _)
set_option maxRecDepth 8192
theorem quartic_srcWt_mem (p : QIx) : srcWt p ∈ ws := by unfold ws; exact @in_image _ _ _ _ srcWt p
private theorem total (d : Bool) (s : Finset Weight) (h : ∀ p : QIx, srcWt p ∈ s) : Module.finrank ℂ (qSpace d) = ∑ w ∈ s, Module.finrank ℂ (qBlock d w) := by rw [←join' d s h,sup_rank]
attribute [local irreducible] ws
theorem quartic_weight_sum (d : Bool) : Module.finrank ℂ (qSpace d) = ∑ w ∈ ws, Module.finrank ℂ (qBlock d w) := total d ws quartic_srcWt_mem
end E7Spin12Sp1InstantonComplex
