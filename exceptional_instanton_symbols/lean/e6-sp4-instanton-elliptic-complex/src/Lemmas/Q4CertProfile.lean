import Lemmas.Q4CertCoords
import Lemmas.Q4CertEntry
namespace E6Sp4InstantonComplex
def q4Source (p : Q4Ix) := q4Var (p.1.val 0) + q4Var (p.1.val 1) + q4Gen p.2
noncomputable def q4Block (d : Bool) (w : Q4Weight) := Submodule.span ℂ (q4Col d '' {p | q4Source p = w})
noncomputable def q4Weights := Finset.univ.image q4Source
def q4Row {k} (t : IncTuple k) : Q4Weight := fun a => ∑ j, q4Var (t.val j) a
private theorem raise {k} (i : Fin 42) (v : CF k) (w : Q4Weight) (h : ∀ t, v t ≠ 0 → q4Row t = w) (t : IncTuple (k+1)) (hn : cwedge (Pi.single i 1) v t ≠ 0) : q4Row t = q4Var i + w := by
  simp only [cwedge,LinearMap.coe_mk,AddHom.coe_mk] at hn
  obtain ⟨j,_,hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  have hi : t.val j = i := by by_contra he; exact hj (by simp [he])
  have hv := h _ (right_ne_zero_of_mul hj)
  funext a; change (∑ l, q4Var (t.val l) a) = _
  rw [Fin.sum_univ_succAbove (fun l => q4Var (t.val l) a) j,hi,←hv]; rfl
theorem q4_column_profile (d : Bool) (p : Q4Ix) (t : IncTuple 4) (hn : q4Col d p t ≠ 0) : q4Row t = q4Source p := by
  have hh : q4Col false p t ≠ 0 := by
    cases d
    · exact hn
    · contrapose! hn; change (if ∃ j, t.val j = 0 then 0 else q4Col false p t) = 0; simp [hn]
  change q4Row t = (q4Var (p.1.val 0) + q4Var (p.1.val 1)) + q4Gen p.2
  rw [add_assoc]; apply raise _ _ _ _ t hh; intro u hu; apply raise _ _ _ _ u hu; intro s hs
  have h := q4_entry_profile p.2 (s.val 0) (s.val 1) (fun he => hs (by simp [splitForm,he]))
  funext a; simpa only [q4Row,Fin.sum_univ_two,Pi.add_apply] using congrFun h a
theorem q4_support (d : Bool) (w : Q4Weight) {v : CF 4} (hv : v ∈ q4Block d w) (t : IncTuple 4) (hn : q4Row t ≠ w) : v t = 0 := by
  let P := (LinearMap.proj (R:=ℂ) (φ:=fun _ : IncTuple 4 => ℂ) t).ker
  have hP : q4Block d w ≤ P := by
    apply Submodule.span_le.mpr; rintro _ ⟨p,hp,rfl⟩; change q4Col d p t = 0; by_contra he; exact hn ((q4_column_profile d p t he).trans hp)
  exact hP hv
private theorem sup_rank (d : Bool) (s : Finset Q4Weight) : Module.finrank ℂ ↥(s.sup (q4Block d)) = ∑ w ∈ s, Module.finrank ℂ (q4Block d w) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert w s hw ih =>
    rw [Finset.sup_insert,Finset.sum_insert hw]
    have hdis : Disjoint (q4Block d w) (s.sup (q4Block d)) := by
      apply Submodule.disjoint_def.mpr; intro v hv₁ hv₂; funext t; by_cases h : q4Row t = w
      · let P := (LinearMap.proj (R:=ℂ) (φ:=fun _ : IncTuple 4 => ℂ) t).ker
        have hs : s.sup (q4Block d) ≤ P := Finset.sup_le (by intro a ha u hu; exact q4_support d a hu t (by rintro e; exact hw ((e.symm.trans h) ▸ ha)))
        exact hs hv₂
      · exact q4_support d w hv₁ t h
    have H := Submodule.finrank_sup_add_finrank_inf_eq (q4Block d w) (s.sup (q4Block d)); rw [hdis.eq_bot,finrank_bot,Nat.add_zero,ih] at H; exact H
set_option maxRecDepth 8192
private theorem in_image {α β} [Fintype α] [DecidableEq β] (f : α → β) (a : α) : f a ∈ Finset.univ.image f := Finset.mem_image_of_mem f (Finset.mem_univ _)
theorem q4_source_mem (p : Q4Ix) : q4Source p ∈ q4Weights := by unfold q4Weights; exact @in_image _ _ _ _ q4Source p
attribute [local irreducible] q4Weights
theorem q4_profile_sum (d : Bool) : Module.finrank ℂ (q4Space d) = ∑ w ∈ q4Weights, Module.finrank ℂ (q4Block d w) := by
  have hj : q4Weights.sup (q4Block d) = q4Space d := by
    rw [q4_coord_span]; apply le_antisymm
    · apply Finset.sup_le; intro w _; exact Submodule.span_mono (Set.image_subset_range _ _)
    · apply Submodule.span_le.mpr; rintro _ ⟨p,rfl⟩; apply Finset.le_sup (f:=q4Block d) (q4_source_mem p); exact Submodule.subset_span ⟨p,rfl,rfl⟩
  rw [←hj,sup_rank]
end E6Sp4InstantonComplex
