import Lemmas.JoinFree

theorem icoBenchmarkFree (n : ℕ) : icoFree (SpectralTuranIcosahedron.extremalIcosa n) := by
  let c (v : Fin n) : Fin 5 := ⟨if v.val < 2 then v.val else 2 + (v.val - 2) % 3, by split <;> omega⟩
  apply icoJoinFree _ c
  · intro a b hab he
    obtain ⟨hne, hor⟩ := hab
    have hne' : a.val ≠ b.val := fun h => hne (Fin.ext h)
    have he' := congrArg Fin.val he
    change (if a.val < 2 then a.val else 2 + (a.val - 2) % 3) = (if b.val < 2 then b.val else 2 + (b.val - 2) % 3) at he'
    split_ifs at he' <;> omega
  · intro i hi
    apply Finset.card_le_one_iff.mpr
    have hv (v : Fin n) (h : v ∈ icoPart c i) : v.val = i.val := by
      have he : c v = i := (Finset.mem_filter.mp h).2
      have he' := congrArg Fin.val he
      change (if v.val < 2 then v.val else 2 + (v.val - 2) % 3) = i.val at he'
      split_ifs at he' <;> omega
    intro a b ha hb
    exact Fin.ext ((hv a ha).trans (hv b hb).symm)
