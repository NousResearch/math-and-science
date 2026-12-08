import Lemmas.QcDelConditional
import Lemmas.QcDelSmall
import Lemmas.QcDelA
import Lemmas.QcDelB
import Lemmas.QcDelC
import Lemmas.QcDelD
import Lemmas.QcDelE
import Lemmas.QcDelF
import Lemmas.QcDelG
import Lemmas.QcZeros
import Lemmas.QcDrop29
namespace E7Su8InstantonComplex.QcDelSum
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option Elab.async false
private lemma fromV (i n : ℕ) (w : QcWeight) (h : Module.finrank ℂ (qcBlock true w) = n) (e : qcRep (qcDec i) = w) : qcRepRank true (qcDec i) = n := by unfold qcRepRank; rw [e,h]
def prev : List (ℕ × ℕ) := [(111113333,15),(111122333,44),(122241122,29),(123340112,0),(123341111,0),(133330112,0),(133331111,0)]
macro "del_prev" nm:ident x:num n:num t:term : command => `(private lemma $nm : qcRepRank true (qcDec $x) = $n := fromV $x $n _ $t (by decide +kernel))
del_prev h1 111113333 15 QcPacked.deleted15
del_prev h2 111122333 44 (QcPacked.ranks44 true)
del_prev h3 122241122 29 QcPacked.ranks34_29.2
del_prev h4 123340112 0 qc_deleted_zeros.1
del_prev h5 123341111 0 qc_deleted_zeros.2.1
del_prev h6 133330112 0 qc_deleted_zeros.2.2.1
del_prev h7 133331111 0 qc_deleted_zeros.2.2.2
lemma prior : qcAllDel prev := qcConsDel h1 <| qcConsDel h2 <| qcConsDel h3 <| qcConsDel h4 <| qcConsDel h5 <| qcConsDel h6 <| qcConsDel h7 <| by simp [qcAllDel]
def big : List (ℕ × ℕ) := [(111222233,113),(111232223,113),(111332222,113),(112221233,113),(112222223,282),(112231223,112),(112232222,278),(112331222,108),(122221133,113),(122221223,278),(122222222,671),(122231123,108),(122231222,261),(122331122,91)]
private lemma cat {a b : List (ℕ × ℕ)} (h : qcAllDel a) (g : qcAllDel b) : qcAllDel (a++b) := by intro p hp; exact (List.mem_append.mp hp).elim (h _) (g _)
private def doneRows := prev ++ qcDelTiny ++ qcDelSmall ++ qcDelA ++ qcDelB ++ qcDelC ++ qcDelD ++ qcDelE ++ qcDelF ++ qcDelG
private lemma doneOK : qcAllDel doneRows := cat (cat (cat (cat (cat (cat (cat (cat (cat prior qc_del_tiny) qc_del_small) qc_del_a) qc_del_b) qc_del_c) qc_del_d) qc_del_e) qc_del_f) qc_del_g
private lemma covered : rest.all (fun p => decide (p ∈ doneRows ++ big)) = true := by decide +kernel
attribute [local irreducible] big doneRows rest qcRepRank qcDec
lemma conditional14 (h : qcAllDel big) : qcOrbitTotal true = 141078 := by
  apply conditional; intro p hp; exact cat doneOK h p (of_decide_eq_true (List.all_eq_true.mp covered p hp))
end E7Su8InstantonComplex.QcDelSum
