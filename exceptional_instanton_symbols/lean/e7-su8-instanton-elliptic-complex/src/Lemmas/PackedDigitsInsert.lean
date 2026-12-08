import Lemmas.PackedDigitsBuild
namespace E7Su8InstantonComplex.LowRankCert.Packed
lemma insert_spec {t t' : T} (v : ℕ → Row) (hv : Reps t v) (p : Option ℕ) (r : Row) (h : insertP t p (tag r) = some t') : ∃ v', Reps t' v' ∧ ∀ S, FitsP S t' v' ↔ FitsP S t v ∧ vec r ∈ S := by
  by_cases hw : wt r < B
  · cases p with
    | none =>
      by_cases hz : enc B r = 0
      · simp [insertP,tag,hw,hz] at h; subst t'
        have e : vec r = 0 := by funext i; change ((val r i:ℤ):ℂ) = 0; rw [low_zero hw (i+1) (by simp [hz]) i (by omega),Int.cast_zero]
        exact ⟨v,hv,fun S => by simp [e]⟩
      · simp [insertP,tag,hw,hz] at h
    | some k =>
      simp [insertP,tag,hw] at h; obtain ⟨⟨hn,hdiv,hnd⟩,rfl⟩ := h
      refine ⟨Function.update v k r,?_,?_⟩
      · intro j d hd; rw [Std.TreeMap.getElem?_insert] at hd
        by_cases hj : k=j
        · subst j; simp at hd; rw [Function.update_self]; exact ⟨hd,hw,hdiv,hnd⟩
        · simp [hj] at hd; simpa [Function.update_of_ne (Ne.symm hj)] using hv j d hd
      · intro S; constructor
        · intro hs; refine ⟨?_,?_⟩
          · intro j d hd; have ne : k ≠ j := by rintro rfl; exact hn (Std.TreeMap.getElem?_eq_some_iff.mp hd).choose
            simpa [Function.update_of_ne (Ne.symm ne)] using hs j d (by simpa [Std.TreeMap.getElem?_insert,ne] using hd)
          · simpa using hs k (tag r) (by simp [tag])
        · rintro ⟨hs,hr⟩ j d hd; by_cases eq : j=k
          · subst j; simpa using hr
          · rw [Std.TreeMap.getElem?_insert] at hd; simp [Ne.symm eq] at hd; simpa [Function.update_of_ne eq] using hs j d hd
  · simp [insertP,tag,hw] at h
end E7Su8InstantonComplex.LowRankCert.Packed
