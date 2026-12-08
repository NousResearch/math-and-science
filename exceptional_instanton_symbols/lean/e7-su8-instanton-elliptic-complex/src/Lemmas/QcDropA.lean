import Lemmas.QcDropPlan
import Lemmas.QcDropCert
import Lemmas.QcInherited66
import Lemmas.QcRank113
namespace E7Su8InstantonComplex.QcPacked.Drop
open LowRankCert
set_option maxHeartbeats 15000000
set_option maxRecDepth 16384
set_option Elab.async false
theorem full_transport (a : ℕ) {n : ℕ} (u : QcWeight) (hu : Module.finrank ℂ (qcBlock false u) = n) (h : qcRep (qcSort (qcRep (qcDec a))) = u) : Module.finrank ℂ (qcBlock false (qcRep (qcDec a))) = n := by rw [qc_full_key_rank,qcSort_eq,h]; exact hu
macro "drop_cert " nm:ident a:num n:num k:num : command => `(section
  private def w : QcWeight := qcRep (qcDec $a)
  private def xs : List QcRaw := eval% qcList (qcPack w)
  private def mat : List Row := eval% xs.map (fast false)
  private def cp : List Row := eval% mat.map CubicCert.clipCode
  private def p : List (ℕ × ℕ) := eval% plan cp
  private def sm : List Row := eval% minor cp p
  private theorem hcp : mat.map CubicCert.clipCode = cp := by decide +kernel
  private theorem hsm : minor cp p = sm := by decide +kernel
  private theorem hr : rank? 1024 sm = some $n := by decide +kernel
  theorem $nm (h : Module.finrank ℂ (qcBlock false (qcRep (qcDec $a))) = $n+$k) : qcRepRank true (qcDec $a) = $n := by
    apply Drop.compare w xs mat p $n $k (by decide +kernel) (by decide +kernel) (by decide +kernel) h (by decide +kernel)
    rw [hcp,hsm]; exact hr
  end)
drop_cert certA 11222233 113 0
theorem rankA : qcRepRank true (qcDec 11222233) = 113 := certA (full_transport _ _ full113 (by decide +kernel))
end E7Su8InstantonComplex.QcPacked.Drop
