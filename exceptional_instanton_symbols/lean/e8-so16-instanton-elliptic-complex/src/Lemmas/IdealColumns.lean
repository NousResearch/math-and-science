import Lemmas.TwoSupport
namespace E8So16InstantonComplex
noncomputable section
abbrev Col : ℕ → Type
  | 0 => Fin 120
  | n+1 => Fin 128 × Col n
instance colFinite (n : ℕ) : Fintype (Col n) := by induction n with | zero => exact inferInstanceAs (Fintype (Fin 120)) | succ n ih => exact instFintypeProd _ _
def wedgeCol : (n : ℕ) → Col n → CF (n+2)
  | 0,g => splitForm g
  | n+1,(i,g) => cwedge (n+2) (axis i) (wedgeCol n g)
lemma expandAxis (k : ℕ) (x : CV) (u : CF k) : cwedge k x u = ∑ i : Fin 128, x i • cwedge k (axis i) u := by
  classical
  ext t
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, cwedge, LinearMap.coe_mk, AddHom.coe_mk, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro j _
  rw [Finset.sum_eq_single (t.1 j)]
  · simp [axis,mul_comm,mul_left_comm,mul_assoc]
  · intro b _ hb; simp [axis,Pi.single_eq_of_ne hb.symm]
  · simp
theorem ideal_columns (n : ℕ) : splitIdeal (n+2) = Submodule.span ℂ (Set.range (wedgeCol n)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨x,u,hu,rfl⟩
      rw [ih] at hu
      rw [expandAxis]
      apply Submodule.sum_mem; intro i _; apply Submodule.smul_mem
      induction hu using Submodule.span_induction with
      | mem y hy => obtain ⟨g,rfl⟩ := hy; exact Submodule.subset_span ⟨(i,g),rfl⟩
      | zero => simp
      | add u v _ _ hu hv => simpa only [map_add] using Submodule.add_mem _ hu hv
      | smul a u _ hu => simpa only [map_smul] using Submodule.smul_mem _ a hu
    · apply Submodule.span_le.mpr
      rintro _ ⟨⟨i,g⟩,rfl⟩
      apply Submodule.subset_span
      exact ⟨axis i, wedgeCol n g, ih ▸ Submodule.subset_span ⟨g,rfl⟩,rfl⟩
lemma projected_columns (n : ℕ) (p : IncTuple (n+2) → Prop) : (splitIdeal (n+2)).map (rowFilter p) = Submodule.span ℂ (Set.range (fun g => rowFilter p (wedgeCol n g))) := by
  rw [ideal_columns,Submodule.map_span,← Set.range_comp]; rfl
end
end E8So16InstantonComplex
