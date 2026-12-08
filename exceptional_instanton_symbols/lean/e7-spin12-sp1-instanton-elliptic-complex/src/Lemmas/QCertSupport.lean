import Lemmas.QCertTwo
namespace E7Spin12Sp1InstantonComplex
private def qPair (i j : Fin 64) (h : i < j) : IncTuple 2 := ⟨![i,j], Fin.strictMono_iff_lt_succ.mpr (by intro x; fin_cases x; exact h)⟩
def qcPairs (g : Fin 69) : List (IncTuple 2) := (List.finRange 64).flatMap fun i => (List.finRange 64).filterMap fun j => if h : i < j then if splitEntry g i j = 0 then none else some (qPair i j h) else none
private lemma qc_mem_pairs (g : Fin 69) (s : IncTuple 2) (hs : splitEntry g (s.val 0) (s.val 1) ≠ 0) : s ∈ qcPairs g := by
  apply List.mem_flatMap.mpr; refine ⟨s.val 0,List.mem_finRange _,List.mem_filterMap.mpr ⟨s.val 1,List.mem_finRange _,?_⟩⟩; rw [dite_eq_left (s.property (show (0:Fin 2)<1 by decide)),ite_eq_right hs]; congr 1; apply Subtype.ext; funext l; fin_cases l <;> rfl

def qcIns {k : ℕ} (i : Fin 64) (s : IncTuple k) : List (IncTuple (k+1)) := (List.finRange (k+1)).filterMap fun l => let f := l.insertNth i s.val; if h : StrictMono f then some ⟨f,h⟩ else none
private lemma qc_mem_ins {k : ℕ} (l : Fin (k+1)) (t : IncTuple (k+1)) : t ∈ qcIns (t.val l) (qcRemove t l) := by
  apply List.mem_filterMap.mpr; refine ⟨l,List.mem_finRange _,?_⟩
  have he : l.insertNth (t.val l) (qcRemove t l).val = t.val := Fin.insertNth_self_removeNth l t.val
  dsimp only; rw [dite_eq_left (he.symm ▸ t.property)]; congr 1; exact Subtype.ext he
private lemma qc_nonzero_wedge {k : ℕ} (i : Fin 64) (a : IncTuple k → ℤ) (t : IncTuple (k+1)) (h : qcIWedge i a t ≠ 0) : ∃ s, a s ≠ 0 ∧ t ∈ qcIns i s := by
  obtain ⟨l,_,hl⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  split at hl <;> rename_i hh
  · subst i; exact ⟨_,(mul_ne_zero_iff.mp hl).2,qc_mem_ins l t⟩
  · contradiction
def qcCand (x : QcRaw) : List (IncTuple 4) := (qcPairs x.2.2).flatMap fun s => (qcIns x.2.1 s).flatMap (qcIns x.1)
theorem qc_support (d : Bool) (x : QcRaw) (t : IncTuple 4) (h : qcEntry d x t ≠ 0) : t ∈ qcCand x := by
  unfold qcEntry at h; split at h; contradiction
  obtain ⟨u,hu,htu⟩ := qc_nonzero_wedge _ _ _ h
  obtain ⟨s,hs,hus⟩ := qc_nonzero_wedge _ _ _ hu
  exact List.mem_flatMap.mpr ⟨_,qc_mem_pairs _ _ hs,List.mem_flatMap.mpr ⟨_,hus,htu⟩⟩
end E7Spin12Sp1InstantonComplex
