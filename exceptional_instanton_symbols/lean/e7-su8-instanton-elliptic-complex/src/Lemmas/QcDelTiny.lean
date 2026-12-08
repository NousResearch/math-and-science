import Lemmas.QcInherited66
namespace E7Su8InstantonComplex
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option Elab.async false
def qcAllDel (ds : List (ℕ × ℕ)) := ∀ p ∈ ds, qcRepRank true (qcDec p.1) = p.2
lemma qcConsDel {p : ℕ × ℕ} {l} (hp : qcRepRank true (qcDec p.1) = p.2) (hl : qcAllDel l) : qcAllDel (p::l) := by
  intro q h; rcases List.mem_cons.mp h with e|hm
  · subst q; exact hp
  · exact hl _ hm
macro "del_proof" nm:ident x:num n:num : command => `(private theorem $nm : qcRepRank true (qcDec $x) = $n := QcPacked.certify (qcRep (qcDec $x)) (eval% qcList (qcPack (qcRep (qcDec $x)))) (by decide +kernel) (by decide +kernel) (by decide +kernel))
del_proof h1 111141233 4
del_proof h2 111230333 4
del_proof h3 111240233 1
del_proof h4 111241133 4
def qcDelTiny : List (ℕ × ℕ) := [(111141233,4),(111230333,4),(111240233,1),(111241133,4)]
theorem qc_del_tiny : qcAllDel qcDelTiny := qcConsDel h1 (qcConsDel h2 (qcConsDel h3 (qcConsDel h4 (by simp [qcAllDel]))))
end E7Su8InstantonComplex
