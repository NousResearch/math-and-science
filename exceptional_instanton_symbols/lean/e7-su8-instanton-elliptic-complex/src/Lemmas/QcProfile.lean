import Lemmas.QcCoord
import Lemmas.QcEntry
namespace E7Su8InstantonComplex
def qcSource (p : QcIx) := qcVar (p.1.val 0) + qcVar (p.1.val 1) + qcGen p.2
noncomputable def qcBlock (d : Bool) (w : QcWeight) := Submodule.span ℂ (qcCol d '' {p | qcSource p = w})
noncomputable def qcWeights := Finset.univ.image qcSource
def qcRow {k} (t : IncTuple k) : QcWeight := fun a => ∑ j, qcVar (t.val j) a
private theorem raise {k} (i : Fin 70) (v : CF k) (w : QcWeight) (h : ∀ t, v t ≠ 0 → qcRow t = w) (t : IncTuple (k+1)) (hn : cwedge (Pi.single i 1) v t ≠ 0) : qcRow t = qcVar i + w := by
  simp only [cwedge,LinearMap.coe_mk,AddHom.coe_mk] at hn
  obtain ⟨j,_,hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  have hi : t.val j = i := by by_contra he; exact hj (by simp [Pi.single_apply,he])
  have hv := h _ (right_ne_zero_of_mul hj)
  funext a; change (∑ l, qcVar (t.val l) a) = _
  rw [Fin.sum_univ_succAbove (fun l => qcVar (t.val l) a) j,hi,←hv]; rfl
theorem qc_column_profile (d : Bool) (p : QcIx) (t : IncTuple 4) (hn : qcCol d p t ≠ 0) : qcRow t = qcSource p := by
  have hh : qcCol false p t ≠ 0 := by
    cases d
    · exact hn
    · contrapose! hn; change (if ∃ j, t.val j = 0 then 0 else qcCol false p t) = 0; simp [hn]
  change qcRow t = (qcVar (p.1.val 0) + qcVar (p.1.val 1)) + qcGen p.2
  rw [add_assoc]; apply raise _ _ _ _ t hh; intro u hu; apply raise _ _ _ _ u hu; intro s hs
  have h := qc_entry_profile p.2 (s.val 0) (s.val 1) (fun he => hs (by simp [splitForm,he]))
  funext a; simpa only [qcRow,Fin.sum_univ_two,Pi.add_apply] using congrFun h a
private theorem supp (d : Bool) (w : QcWeight) {v : CF 4} (hv : v ∈ qcBlock d w) (t : IncTuple 4) (hn : qcRow t ≠ w) : v t = 0 := by
  let P := (LinearMap.proj (R:=ℂ) (φ:=fun _ : IncTuple 4 => ℂ) t).ker
  have hP : qcBlock d w ≤ P := by
    apply Submodule.span_le.mpr; rintro _ ⟨p,hp,rfl⟩; change qcCol d p t = 0; by_contra he; exact hn ((qc_column_profile d p t he).trans hp)
  exact hP hv
private theorem sup_rank (d : Bool) (s : Finset QcWeight) : Module.finrank ℂ ↥(s.sup (qcBlock d)) = ∑ w ∈ s, Module.finrank ℂ (qcBlock d w) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert w s hw ih =>
    rw [Finset.sup_insert,Finset.sum_insert hw]
    have hdis : Disjoint (qcBlock d w) (s.sup (qcBlock d)) := by
      apply Submodule.disjoint_def.mpr; intro v hv₁ hv₂; funext t; by_cases h : qcRow t = w
      · let P := (LinearMap.proj (R:=ℂ) (φ:=fun _ : IncTuple 4 => ℂ) t).ker
        have hs : s.sup (qcBlock d) ≤ P := Finset.sup_le (by intro a ha u hu; exact supp d a hu t (by rintro e; exact hw ((e.symm.trans h) ▸ ha)))
        exact hs hv₂
      · exact supp d w hv₁ t h
    have H := Submodule.finrank_sup_add_finrank_inf_eq (qcBlock d w) (s.sup (qcBlock d)); rw [hdis.eq_bot,finrank_bot,Nat.add_zero,ih] at H; exact H
private theorem total (d : Bool) (s : Finset QcWeight) (hs : ∀ p : QcIx, qcSource p ∈ s) : Module.finrank ℂ (qcSpace d) = ∑ w ∈ s, Module.finrank ℂ (qcBlock d w) := by
  have hj : s.sup (qcBlock d) = qcSpace d := by
    rw [qc_coord_span]; apply le_antisymm
    · apply Finset.sup_le; intro w _; exact Submodule.span_mono (Set.image_subset_range _ _)
    · apply Submodule.span_le.mpr; rintro _ ⟨p,rfl⟩; apply Finset.le_sup (f:=qcBlock d) (hs p); exact Submodule.subset_span ⟨p,rfl,rfl⟩
  rw [←hj,sup_rank]
set_option maxRecDepth 8192
private theorem in_image {α β} [Fintype α] [DecidableEq β] (f : α → β) (a : α) : f a ∈ Finset.univ.image f := Finset.mem_image_of_mem f (Finset.mem_univ _)
theorem qc_source_mem (p : QcIx) : qcSource p ∈ qcWeights := by unfold qcWeights; exact @in_image _ _ _ _ qcSource p
attribute [local irreducible] qcWeights
theorem qc_profile_sum (d : Bool) : Module.finrank ℂ (qcSpace d) = ∑ w ∈ qcWeights, Module.finrank ℂ (qcBlock d w) := total d qcWeights qc_source_mem
end E7Su8InstantonComplex
