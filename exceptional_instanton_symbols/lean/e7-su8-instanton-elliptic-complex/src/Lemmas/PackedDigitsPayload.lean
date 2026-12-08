import Lemmas.PackedDigitsSound
namespace E7Su8InstantonComplex.LowRankCert.Packed
lemma lift_payload (rs : List Row) (bs : List (D × Plan)) (h : rs.map tag = bs.map Prod.fst) : ∃ xs : List (Row × Plan), xs.map Prod.fst = rs ∧ xs.map (fun p => (tag p.1,p.2)) = bs := by
  induction rs generalizing bs with
  | nil => cases bs <;> simp_all
  | cons r rs ih =>
    cases bs with
    | nil => simp at h
    | cons b bs => obtain ⟨d,c⟩ := b; simp only [List.map_cons,List.cons.injEq] at h; obtain ⟨xs,he,hf⟩ := ih bs h.2; exact ⟨(r,c)::xs,by simp [he],by simp [h.1,hf]⟩
theorem payload_rank (rs : List Row) (bs : List (D × Plan)) {n : ℕ} (ht : rs.map tag = bs.map Prod.fst) (hr : (run ∅ bs).map (fun t => t.size) = some n) : Module.finrank ℂ (space rs) = n := by
  obtain ⟨xs,hh,rfl⟩ := lift_payload rs bs ht
  cases h : run ∅ (xs.map (fun p => (tag p.1,p.2))) with
  | none => simp [h] at hr
  | some t => simp [h] at hr; rw [← hh,←hr]; exact packed_rank xs h
end E7Su8InstantonComplex.LowRankCert.Packed
