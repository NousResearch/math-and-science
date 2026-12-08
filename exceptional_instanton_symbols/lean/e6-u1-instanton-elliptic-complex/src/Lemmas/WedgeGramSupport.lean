import Lemmas.WedgeGramBlocks
namespace E6InstantonComplex
private abbrev J := Fin 27
private abbrev G := WGGrade
set_option maxHeartbeats 800000 in
private lemma fullJ : ∀ a b c : J, wgAlbertGrade b ^^^ wgAlbertGrade c ≠ wgAlbertGrade a → rcJEntry a b c = 0 := by decide +kernel
set_option maxHeartbeats 5000000 in
private lemma fullD : ∀ i : Fin 52, ∀ b c : J, let p := derivPick i; wgAlbertGrade b ^^^ wgAlbertGrade c ≠ wgAlbertGrade p.1 ^^^ wgAlbertGrade p.2 → DSp.entry p.1 p.2 b c = 0 := by intro i; fin_cases i <;> decide +kernel
private lemma hgAxis (a b : Fin 54) (same : rcHalf a = rcHalf b) : wgIndexGrade a ^^^ wgIndexGrade b = wgAlbertGrade (rcReal a) ^^^ wgAlbertGrade (rcReal b) := by
  unfold wgIndexGrade; rw [same]; rcases h : rcHalf b with _|_ <;> simp only [Bool.false_eq_true,ite_false,ite_true,Fin.xor_zero]
  generalize wgAlbertGrade (rcReal a) = x; generalize wgAlbertGrade (rcReal b) = y; revert x y; decide +kernel
private lemma hgMixed (a b : Fin 54) (ha : rcHalf a = false) (hb : rcHalf b = true) : wgIndexGrade a ^^^ wgIndexGrade b = (wgAlbertGrade (rcReal a) ^^^ wgAlbertGrade (rcReal b)) ^^^ 32 := by
  simp [wgIndexGrade,ha,hb,Fin.xor_assoc (show 64=2^6 by decide)]
private lemma upperSupport (k : TFLabel) (a b : Fin 54) (h : tfEntry k a b ≠ 0) : wgIndexGrade a ^^^ wgIndexGrade b = wgGenGrade k := by
  cases k with
  | inl i =>
    by_cases hc : rcHalf a = rcHalf b
    · rw [hgAxis a b hc]; by_contra ht; exact h (by simp [tfEntry,rcInt2,hc,fullD i (rcReal a) (rcReal b) ht])
    · exact (h (by simp [tfEntry,rcInt2,hc])).elim
  | inr i =>
    cases ha : rcHalf a <;> cases hb : rcHalf b <;> simp [tfEntry,ha,hb] at h
    rw [hgMixed a b ha hb]; apply congrArg (· ^^^ (32:G)); by_contra ht; exact h (fullJ i _ _ ht)
theorem wgSupport (k : TFLabel) (a b : Fin 54) (hh : wgEntry k a b ≠ 0) : wgIndexGrade a ^^^ wgIndexGrade b = wgGenGrade k := by
  unfold wgEntry at hh; split_ifs at hh with hab hba
  · exact upperSupport k a b hh
  · rw [Fin.xor_comm]; apply upperSupport; simpa using hh
  · exact (hh rfl).elim
end E6InstantonComplex
