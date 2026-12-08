import Lemmas.QcRank34
import Lemmas.QcRank12
import Lemmas.QcRank44
import Lemmas.QcDel15
import Lemmas.QcSmall
import Lemmas.QcInherit
import Lemmas.QcFullKey
namespace E7Su8InstantonComplex
noncomputable def qcRepRank (d : Bool) (k : List ℤ) := Module.finrank ℂ (qcBlock d (qcRep k))
def qcKnown := ([([0,1,1,2,2,3,3,4],1),([0,1,2,2,2,2,3,4],3),([1,1,1,1,2,3,3,4],4),([0,1,1,2,3,3,3,3],4),([0,2,2,2,2,2,2,4],10),([0,1,2,2,2,3,3,3],12),([1,1,1,2,2,2,3,4],12),([1,1,1,1,3,3,3,3],15),([1,1,2,2,2,2,2,4],34),([0,2,2,2,2,2,3,3],34),([1,1,1,2,2,3,3,3],44)] : List (List ℤ × ℕ))
private lemma fromV (d : Bool) {k : List ℤ} {n : ℕ} (f : QcWeight) (h : Module.finrank ℂ (qcBlock d f) = n) (e : qcRep k = f) : qcRepRank d k = n := by unfold qcRepRank; rw [e,h]
theorem qc_known_ranks (k : List ℤ) (n : ℕ) (h : (k,n) ∈ qcKnown) : qcRepRank false k = n := by
  simp only [qcKnown,List.mem_cons,List.mem_nil_iff,or_false,Prod.mk.injEq] at h
  have A := qc_small_ranks false; have B := QcPacked.ranks10_12 false; have C := QcPacked.ranks34 false
  rcases h with h|h|h|h|h|h|h|h|h|h|h <;> obtain ⟨rfl,rfl⟩ := h
  exacts [fromV _ _ A.1 (by decide +kernel),fromV _ _ A.2.1 (by decide +kernel),fromV _ _ A.2.2.1 (by decide +kernel),fromV _ _ A.2.2.2 (by decide +kernel),fromV _ _ B.1 (by decide +kernel),fromV _ _ B.2.1 (by decide +kernel),fromV _ _ B.2.2 (by decide +kernel),fromV _ _ QcPacked.full15 (by decide +kernel),fromV _ _ C.1 (by decide +kernel),fromV _ _ C.2 (by decide +kernel),fromV _ _ (QcPacked.ranks44 false) (by decide +kernel)]
def qcExtreme (k : List ℤ) := decide ((∃ u, qcVar 0 u=1 ∧ qcRep k u=0) ∨ ∃ u, qcVar 0 u=0 ∧ qcRep k u=4)
theorem qc_inherit_known (k : List ℤ) (n : ℕ) (h : (qcKey false (qcRep k),n) ∈ qcKnown) (hx : qcExtreme k = true) : qcRepRank true k = n := by
  unfold qcRepRank; rw [qc_inherit_extreme _ (of_decide_eq_true hx),qc_full_key_rank]; exact qc_known_ranks _ _ h
end E7Su8InstantonComplex
