import Lemmas.QuarticUnaffected
import Lemmas.QCertRoot65
import Lemmas.QCertTotal
namespace E7Spin12Sp1InstantonComplex
/-- These deleted fibers inherit their numerical values without another elimination. -/
def extRankKnown : List (List ℤ × ℕ) := [([-4,-4,-2,-2,-2,-2,0],1),([-4,-4,-2,-2,0,0,-2],1),([-4,-4,-2,-2,0,0,0],2),([-4,-4,-2,-2,0,0,2],1),([-4,-4,-2,-2,2,2,0],1),([-4,-4,-2,0,0,2,-2],1),([-4,-4,-2,0,0,2,0],2),([-4,-4,-2,0,0,2,2],1),([-4,-4,0,0,0,0,-2],4),([-4,-4,0,0,0,0,0],8),([-4,-4,0,0,0,0,2],4),([-4,-4,0,0,2,2,-2],1),([-4,-4,0,0,2,2,0],2),([-4,-4,0,0,2,2,2],1),([-4,-4,2,2,2,2,0],1),([-4,-2,-2,-2,2,4,0],1),([-4,-2,-2,0,0,4,-2],1),([-4,-2,-2,0,0,4,0],2),([-4,-2,-2,0,0,4,2],1),([-4,-2,0,0,2,4,-2],1),([-4,-2,0,0,2,4,0],2),([-4,-2,0,0,2,4,2],1),([-4,-2,2,2,2,4,0],1),([-4,0,0,0,0,4,-2],4),([-4,0,0,0,0,4,0],8),([-4,0,0,0,0,4,2],4),([-4,0,0,2,2,4,-2],1),([-4,0,0,2,2,4,0],2),([-4,0,0,2,2,4,2],1)]
private def fullKnown : List (List ℤ × ℕ) := [([0,0,0,0,4,4,0],8),([0,0,0,0,4,4,2],4),([0,0,2,2,4,4,0],2),([0,0,2,2,4,4,2],1),([2,2,2,2,4,4,0],1)]
private theorem fullKnown_spec (k : List ℤ) (n : ℕ) (h : (k,n) ∈ fullKnown) : qcRepRank false k = n := by
  obtain ⟨a,_,b,_,c,_,d,_,e,_⟩ := qc_root65_batch
  simp only [fullKnown,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> assumption
private theorem audit : extRankKnown.all (fun p => decide ((repWt true p.1) 0 < -2 ∧ (qcListKey false (List.ofFn (repWt true p.1)),p.2) ∈ fullKnown)) = true := by decide +kernel
theorem inherited_deleted_ranks (k : List ℤ) (n : ℕ) (h : (k,n) ∈ extRankKnown) : qcRepRank true k = n := by
  have hp := of_decide_eq_true (List.all_eq_true.mp audit _ h)
  have he := deletion_extreme_rank (repWt true k) 0 hp.1
  rw [←qc_key_ofFn] at he
  exact he.trans (fullKnown_spec _ _ hp.2)
end E7Spin12Sp1InstantonComplex
