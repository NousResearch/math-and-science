import Lemmas.BicolorInsertion
import Mathlib.GroupTheory.Perm.Fin
namespace CartanClassicalInstantonSymbols.Bicolor
variable {k : ℕ} {E : Type*} [LinearOrder E]
abbrev embSet (t : Fin k ↪o E) : Finset E := (Set.powersetCard.ofFinEmbEquiv t).val
lemma mem_embSet (t : Fin k ↪o E) (e : E) : e ∈ embSet t ↔ e ∈ Set.range t := Set.powersetCard.mem_ofFinEmbEquiv_iff_mem_range t e
lemma embSet_rank (t : Fin k ↪o E) (i : Fin k) : ((embSet t).filter (· < t i)).card = i.val := by
  classical
  change ((Finset.univ.map t.toEmbedding).filter _).card = _
  rw [Finset.filter_map,Finset.card_map,← Fin.card_Iio]
  congr 1; ext l; simp
lemma normal_deleted_cons (a : Fin (k+2)) (t : Fin (k+1) ↪o E) (i : Fin (k+1)) : normal a (Fin.cons (t i) (t ∘ i.succAbove)) = (-1 : ℂ)^i.val • Finsupp.single (a,t) 1 := by
  have h : Fin.cons (t i) (t ∘ i.succAbove) = t ∘ ⇑i.cycleRange⁻¹ := by
    funext l; rcases i.cycleRange.surjective l with ⟨m,rfl⟩
    refine i.succAboveCases ?_ (fun u => ?_) m
    · simp [Function.comp_def]
    · simp [Function.comp_def,Fin.cycleRange_succAbove]
  rw [h,bicolor_normal_perm,normal_increasing,sgn_inv]
  simp [sgn,Fin.sign_cycleRange]
noncomputable def insEmb (e : E) (t : Fin k ↪o E) (h : e ∉ embSet t) : Fin (k+1) ↪o E := Set.powersetCard.ofFinEmbEquiv.symm ⟨Insert.insert e (embSet t),by change (Insert.insert e (embSet t)).card = k+1; rw [Finset.card_insert_of_notMem h]; exact congrArg (· + 1) (Set.powersetCard.ofFinEmbEquiv t).property⟩
@[simp] lemma embSet_insEmb (e : E) (t : Fin k ↪o E) (h : e ∉ embSet t) : embSet (insEmb e t h) = Insert.insert e (embSet t) := by simp [embSet,insEmb]
theorem normal_cons_sorted (a : Fin (k+2)) (e : E) (t : Fin k ↪o E) : normal a (Fin.cons e t) = if h : e ∈ embSet t then 0 else (-1 : ℂ)^((embSet t).filter (· < e)).card • Finsupp.single (a,insEmb e t h) 1 := by
  classical
  split_ifs with h
  · have hn : ¬ Function.Injective (Fin.cons e (t : Fin k → E)) := fun inj => (Fin.cons_injective_iff.mp inj).1 ((mem_embSet t e).mp h)
    simp [normal,hn]
  · let T := insEmb e t h
    have hT : embSet T = Insert.insert e (embSet t) := embSet_insEmb ..
    obtain ⟨i,hi⟩ := (mem_embSet T e).mp (by simp [hT])
    have he : T ∘ i.succAbove = t := by
      apply (T.strictMono.comp i.strictMono_succAbove).eq_of_range_eq t.strictMono
      ext z; constructor
      · rintro ⟨l,rfl⟩
        have hz : T (i.succAbove l) ∈ embSet T := (mem_embSet ..).mpr ⟨_,rfl⟩
        rw [hT,Finset.mem_insert] at hz
        exact (mem_embSet ..).mp (hz.resolve_left (by rw [← hi]; exact fun v => i.succAbove_ne l (T.injective v)))
      · intro hz
        have hz' := (mem_embSet t z).mpr hz
        obtain ⟨m,rfl⟩ := (mem_embSet T z).mp (by simp [hT,hz'])
        obtain ⟨l,hl⟩ := Fin.exists_succAbove_eq (show m ≠ i by rintro rfl; exact h (hi ▸ hz'))
        exact ⟨l,congrArg T hl⟩
    have hr := embSet_rank T i
    rw [hi,hT,Finset.filter_insert,ite_eq_right (lt_irrefl e)] at hr
    simpa only [hi,he,hr] using normal_deleted_cons a T i
end CartanClassicalInstantonSymbols.Bicolor
