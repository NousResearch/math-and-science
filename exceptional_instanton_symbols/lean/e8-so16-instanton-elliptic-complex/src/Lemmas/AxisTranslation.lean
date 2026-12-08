import Lemmas.AxisCharacter
namespace E8So16InstantonComplex
private def mate (g : Fin 120) (t : Fin 4) : Fin 120 := if g.val < 8 then g else Fin.ofNat 120 (8+4*((g.val-8)/4)+t.val)
private def Match (g g' : Fin 120) (d : SymByte) : Prop := symJump g' = symJump g ∧ symOcc g' = symOcc g ∧ symPhase g' = symPhase g ∧ symPat g' = symPat g ^^^ (d &&& symOcc g)
private instance (g g' d) : Decidable (Match g g' d) := by unfold Match; infer_instance
private def test (g : Fin 120) (d : SymByte) : Bool := decide (∃ t : Fin 4, Match g (mate g t) d)
private def chunk (n : Fin 15) := (List.range 8).all fun k => (List.range 256).all fun d => test (Fin.ofNat 120 (8*n.val+k)) (BitVec.ofNat 8 d)
set_option maxRecDepth 20000
set_option maxHeartbeats 4800000
private lemma certificate (n : Fin 15) : chunk n = true := by fin_cases n <;> decide +kernel
private lemma findMatch (g : Fin 120) (d : SymByte) : ∃ g', Match g g' d := by
  let n : Fin 15 := ⟨g.val/8,by omega⟩
  have h := List.all_eq_true.mp (certificate n) (g.val%8) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  have u := List.all_eq_true.mp h d.toNat (List.mem_range.mpr d.isLt)
  change test (Fin.ofNat 120 (8*n.val+g.val%8)) (BitVec.ofNat 8 d.toNat) = true at u
  have e : Fin.ofNat 120 (8*n.val+g.val%8) = g := by apply Fin.ext; simp [n, Nat.div_add_mod]
  simp only [e,BitVec.ofNat_toNat,BitVec.setWidth_eq,test,decide_eq_true_eq] at u
  obtain ⟨t,ht⟩ := u; exact ⟨_,ht⟩
private lemma translateChar (g g' : Fin 120) (d s : SymByte) (h : Match g g' d) : symCharacter g (s ^^^ d) = symSgn (symConst g ^^ symConst g' ^^ symParity (d &&& symPhase g)) * symCharacter g' s := by
  obtain ⟨_,ho,hp,ht⟩ := h
  simp only [symCharacter,symDist,symParity_add,ho,hp,ht]
  have iff' (x a p : SymByte) : x ^^^ a = p ↔ x = p ^^^ a := ⟨fun h => by simp [← h],fun h => by simp [h]⟩
  simp only [iff']; split_ifs
  · rw [← symSign_add]; congr 1
    generalize symConst g = a; generalize symConst g' = b; generalize symParity (s &&& symPhase g) = c; generalize symParity (d &&& symPhase g) = e
    cases a <;> cases b <;> cases c <;> cases e <;> rfl
  · rw [mul_zero]
lemma symEntry_translate (m : Fin 128) (g : Fin 120) : ∃ (g' : Fin 120) (a : ℤ), ∀ i j : Fin 128, symEntry g (splitMask (xorIdx m i)) (splitMask (xorIdx m j)) = a * symEntry g' (splitMask i) (splitMask j) := by
  let d := BitVec.ofNat 8 (splitMask m)
  obtain ⟨g',h⟩ := findMatch g d
  refine ⟨g',symSgn (symConst g ^^ symConst g' ^^ symParity (d &&& symPhase g)),fun i j => ?_⟩
  rw [symCharacter_entry,symCharacter_entry,xorIdx_mask,xorIdx_mask,BitVec.ofNat_xor]
  have jump := h.1
  have eqv : splitMask i ^^^ splitMask m = symRow g (splitMask j ^^^ splitMask m) ↔ splitMask i = symRow g' (splitMask j) := by
    unfold symRow; rw [jump,Nat.xor_right_comm (splitMask j)]; exact Nat.xor_left_inj
  simp only [eqv]; split_ifs
  · exact translateChar g g' d _ h
  · rw [mul_zero]
end E8So16InstantonComplex
