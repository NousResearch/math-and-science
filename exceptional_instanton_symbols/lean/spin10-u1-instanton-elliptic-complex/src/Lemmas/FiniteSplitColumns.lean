import Lemmas.SplitGamma
namespace Spin10InstantonComplex
noncomputable section
abbrev SG := Option {p : Fin 10 × Fin 10 // p.1 < p.2}
def splitColumn (g : SG) : CF 2 := g.elim splitJ (fun p => splitCol p.val.1 p.val.2)
def tailIdx : ℕ → Type
  | 0 => SG
  | n+1 => Fin 32 × tailIdx n
def tailColumn : (n : ℕ) → tailIdx n → CF (n+2)
  | 0, g => splitColumn g
  | n+1, (a,g) => cwedge (n+2) (axis a) (tailColumn n g)
def cwedgeFirst (k : ℕ) (w : CF k) : CV →ₗ[ℂ] CF (k+1) where
  toFun x := cwedge k x w
  map_add' x y := by ext t; simp [cwedge,mul_add,add_mul,Finset.sum_add_distrib]
  map_smul' r x := by ext t; simp [cwedge, Finset.mul_sum,mul_left_comm,mul_assoc]
theorem splitTail_span_columns (n : ℕ) : splitTail n = Submodule.span ℂ (Set.range (tailColumn n)) := by
  induction n with
  | zero =>
    change Submodule.span ℂ _ = Submodule.span ℂ _
    congr 1; ext w; constructor
    · rintro (rfl | ⟨m,n,hm,rfl⟩)
      · exact ⟨none,rfl⟩
      · exact ⟨some ⟨(m,n),hm⟩, rfl⟩
    · rintro ⟨(_|p), rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨p.val.1,p.val.2,p.property,rfl⟩
  | succ n ih =>
    let T := Submodule.span ℂ (Set.range (tailColumn (n+1)))
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro v ⟨x,w,hw,rfl⟩
      rw [ih] at hw
      have hb (g : tailIdx n) : cwedge (n+2) x (tailColumn n g) ∈ T := by
        let L := cwedgeFirst (n+2) (tailColumn n g)
        change L x ∈ T
        rw [← (Pi.basisFun ℂ (Fin 32)).sum_repr x, map_sum]
        apply T.sum_mem
        intro i _; rw [map_smul]; apply T.smul_mem
        exact Submodule.subset_span ⟨(i,g), by simp [tailColumn,L,cwedgeFirst,axis]⟩
      change cwedge (n+2) x w ∈ T
      exact (Submodule.span_le.mpr (by rintro _ ⟨g,rfl⟩; exact hb g) : Submodule.span ℂ (Set.range (tailColumn n)) ≤ T.comap (cwedge (n+2) x)) hw
    · apply Submodule.span_le.mpr
      rintro _ ⟨⟨a,g⟩,rfl⟩
      exact Submodule.subset_span ⟨axis a,tailColumn n g,ih ▸ Submodule.subset_span (Set.mem_range_self g),rfl⟩
end
end Spin10InstantonComplex
