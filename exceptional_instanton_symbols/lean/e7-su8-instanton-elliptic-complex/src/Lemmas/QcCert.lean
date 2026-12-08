import Lemmas.QcPackedRank
import Lemmas.QcLookup
import Lemmas.CubicPairsCheck
namespace E7Su8InstantonComplex.QcPacked
open CubicCert
private theorem image (w : QcWeight) (xs : List QcRaw) (hx : qcList (qcPack w) = xs) (hv : qcSrcOK w xs = true) : qcRaw '' {p | qcSource p = w} = {x | x ∈ xs} := by
  ext x; constructor
  · rintro ⟨p,hp,rfl⟩; rw [←hx]; exact qc_list_cover p hp
  · intro hm; have h := of_decide_eq_true (List.all_eq_true.mp hv x hm); exact ⟨qcUnraw x h.1,h.2,by rfl⟩
theorem certify {d : Bool} (w : QcWeight) (xs : List QcRaw) {n : ℕ} (hx : qcList (qcPack w) = xs) (hv : qcSrcOK w xs = true) (hr : LowRankCert.rank? 1024 (xs.map (fast d)) = some n) : Module.finrank ℂ (qcBlock d w) = n := block_rank d (image w xs hx hv) (fun x _ => pairs_eq x.2.2) hr
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
private def w : QcWeight := ![1,1,1,1,3,3,3,3]
private def xs : List QcRaw := eval% qcList (qcPack w)
theorem full15 : Module.finrank ℂ (qcBlock false w) = 15 := certify w xs (by decide +kernel) (by decide +kernel) (by decide +kernel)
end E7Su8InstantonComplex.QcPacked
