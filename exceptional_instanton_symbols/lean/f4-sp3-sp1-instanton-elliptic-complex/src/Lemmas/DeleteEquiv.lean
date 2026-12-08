import Lemmas.SplitDefs
import Lemmas.CoordDims
namespace F4Sp3Sp1InstantonComplex
abbrev hasI {k : ℕ} (i : Fin 28) (t : IncTuple k) := ∃ j, t.val j = i
def delT {k : ℕ} (t : IncTuple (k+1)) (j : Fin (k+1)) : IncTuple k := ⟨t.val ∘ j.succAbove,t.property.comp (Fin.strictMono_succAbove _)⟩
private lemma delSet {k : ℕ} (t : IncTuple (k+1)) (j : Fin (k+1)) : Set.range (delT t j).val = Set.range t.val \ {t.val j} := by
  ext a; constructor
  · rintro ⟨b,rfl⟩; exact ⟨⟨j.succAbove b,rfl⟩,fun h => j.succAbove_ne b (t.property.injective h)⟩
  · rintro ⟨⟨b,rfl⟩,hb⟩; have hbj : b ≠ j := fun h => hb (congrArg t.val h)
    obtain ⟨l,hl⟩ := Fin.exists_succAbove_eq hbj
    exact ⟨l,congrArg t.val hl⟩
abbrev HasT (i : Fin 28) (k : ℕ) := {t : IncTuple (k+1) // hasI i t}
abbrev MissT (i : Fin 28) (k : ℕ) := {t : IncTuple k // ¬hasI i t}
private noncomputable def dropI {i : Fin 28} {k : ℕ} (t : HasT i k) : MissT i k :=
  ⟨delT t.val t.property.choose,by
    intro h
    have hh : i ∈ Set.range (delT t.val t.property.choose).val := h
    rw [delSet,t.property.choose_spec] at hh
    exact hh.2 rfl⟩
private lemma drop_bij (i : Fin 28) (k : ℕ) : Function.Bijective (dropI (i:=i) (k:=k)) := by
  classical
  constructor
  · intro a b hab
    have h₁ := congrArg (fun t : MissT i k => Set.range t.val.val) hab
    change Set.range (delT a.val a.property.choose).val = Set.range (delT b.val b.property.choose).val at h₁
    rw [delSet,delSet,a.property.choose_spec,b.property.choose_spec] at h₁
    apply Subtype.ext; apply Subtype.ext; apply a.val.property.eq_of_range_eq b.val.property
    have ha : i ∈ Set.range a.val.val := a.property
    have hb : i ∈ Set.range b.val.val := b.property
    ext j; by_cases h : j=i
    · subst j; exact iff_of_true ha hb
    · have h' := Set.ext_iff.mp h₁ j; simpa [h] using h'
  · intro a
    let s := (tupleSetEquiv 28 k a.val).val
    have hs : s.card = k := (tupleSetEquiv 28 k a.val).property
    have hcoe : (s : Set (Fin 28)) = Set.range a.val.val := by ext j; simp [s,tupleSetEquiv]
    have hn : i ∉ s := by intro h; apply a.property; change i ∈ Set.range a.val.val; rwa [←hcoe]
    let t := (tupleSetEquiv 28 (k+1)).symm ⟨insert i s,by simp [hn,hs]⟩
    have htr : Set.range t.val = insert i (s : Set (Fin 28)) := by
      change Set.range (fun j => (insert i s).orderEmbOfFin _ j) = _
      rw [Finset.range_orderEmbOfFin]; simp
    have ht : hasI i t := by change i ∈ Set.range t.val; rw [htr]; simp
    refine ⟨⟨t,ht⟩,?_⟩
    apply Subtype.ext; apply Subtype.ext; apply (delT t ht.choose).property.eq_of_range_eq a.val.property
    rw [delSet,ht.choose_spec,htr,←hcoe]; ext j; simp; grind
theorem deletion_equiv (i : Fin 28) (k : ℕ) : ∃ e : HasT i k ≃ MissT i k, ∀ t, (e t).val = delT t.val t.property.choose := ⟨Equiv.ofBijective _ (drop_bij i k),fun _ => rfl⟩
end F4Sp3Sp1InstantonComplex
