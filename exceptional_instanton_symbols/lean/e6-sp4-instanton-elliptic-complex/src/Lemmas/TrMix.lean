import Lemmas.TrCols
namespace E6Sp4InstantonComplex
noncomputable section
def trA : Fin 36 → Fin 36 := ![1,16,27,34,0,15,26,33,0,15,26,33,3,3,2,2,5,5,4,4,7,7,6,6,18,18,17,17,20,20,19,19,29,29,28,28]
def trB : Fin 36 → Fin 36 := ![1,16,27,34,8,21,30,35,8,21,30,35,9,9,10,10,11,11,12,12,13,13,14,14,22,22,23,23,24,24,25,25,31,31,32,32]
def trSA (g : Fin 36) : ℤ := if g.val<8 then -1 else if g.val<12 then 1 else if g.val%4=0 ∨ g.val%4=3 then 1 else -1
def trSB (g : Fin 36) : ℤ := if g.val<4 then 0 else -1
def trGExp (g : Fin 36) : ℕ := if g.val<4 then 1 else if g.val<8 then 0 else if g.val<12 then 1 else g.val%2
def trMix (f : Fin 36 → CF 2) (g : Fin 36) := (trSA g : ℂ) • f (trA g) + (trSB g : ℂ) • f (trB g)
private theorem mixCover : ∀ j : Fin 36, (∃ g : Fin 36, trA g=j ∧ trSA g = -1 ∧ trSB g = 0) ∨ ∃ a b : Fin 36, trA a = trA b ∧ trB a = trB b ∧ trSA a = 1 ∧ trSA b = -1 ∧ trSB a = -1 ∧ trSB b = -1 ∧ (trA a = j ∨ trB a = j) := by decide +kernel
theorem trMixSpan (f : Fin 36 → CF 2) : Submodule.span ℂ (Set.range (trMix f)) = Submodule.span ℂ (Set.range f) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr; rintro _ ⟨g,rfl⟩; unfold trMix
    apply Submodule.add_mem <;> apply Submodule.smul_mem <;> exact Submodule.subset_span ⟨_,rfl⟩
  · let T := Submodule.span ℂ (Set.range (trMix f))
    have m (g : Fin 36) : trMix f g ∈ T := Submodule.subset_span ⟨g,rfl⟩
    apply Submodule.span_le.mpr; rintro _ ⟨j,rfl⟩; change f j ∈ T
    rcases mixCover j with ⟨g,rfl,ha,hb⟩ | ⟨a,b,ha,hb,sa,sb,ta,tb,hj⟩
    · have h := T.neg_mem (m g); simpa [trMix,ha,hb] using h
    · have p := m a; have q := m b
      simp only [trMix,←ha,←hb,sa,sb,ta,tb,Int.cast_one,Int.cast_neg,one_smul,neg_one_smul] at p q
      rcases hj with rfl|rfl
      · have aux (u v : CF 2) : (1/2:ℂ) • ((u+-v)-(-u+-v)) = u := by module
        simpa only [aux] using T.smul_mem (1/2:ℂ) (T.sub_mem p q)
      · have aux (u v : CF 2) : (-1/2:ℂ) • ((u+-v)+(-u+-v)) = v := by module
        simpa only [aux] using T.smul_mem (-1/2:ℂ) (T.add_mem p q)
end
end E6Sp4InstantonComplex
