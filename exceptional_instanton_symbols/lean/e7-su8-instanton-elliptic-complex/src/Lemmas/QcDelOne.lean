import Lemmas.QcDel14
import Lemmas.QcDrop283
namespace E7Su8InstantonComplex.QcDelSum
open QcPacked.Drop
set_option maxRecDepth 8192
private lemma mask : big.all (fun p => decide ((p.1=122222222 ∧ p.2=671) ∨ ((p.1-100000000,p.2) ∈ table13 ∧ qcDec p.1 = qcDec (p.1-100000000)))) = true := by decide +kernel
attribute [local irreducible] big table13 qcRep qcDec qcRepRank
lemma conditional671 (h : qcRepRank true (qcDec 122222222) = 671) : qcOrbitTotal true = 141078 := by
  apply conditional14; intro p hp; rcases of_decide_eq_true (List.all_eq_true.mp mask p hp) with ⟨ha,hn⟩|⟨hm,e⟩
  · rw [ha,hn,h]
  · rw [e]; exact ranks13 _ _ hm
end E7Su8InstantonComplex.QcDelSum
