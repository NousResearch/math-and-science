import Lemmas.WalshQuarticNumericCenterFull
import Lemmas.WalshQuarticNumericNoncentral
namespace Spin10InstantonComplex.WQ
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
theorem center_pair : rp 74898 = (195,180) := Prod.ext center_full center_deleted
def representatives : List Nat := 74898 :: nearKeys
theorem contributions_cons (w : Nat) (ks : List Nat) (v : Nat × Nat) (vs : List (Nat × Nat)) : contributions (w::ks) (v::vs) = (nPerm w * v.1,nPerm w * v.2) + contributions ks vs := by simp only [contributions,List.zipWith_cons_cons,List.sum_cons]
theorem quartic_numeric : contributions representatives (representatives.map rp) = (20803,19409) := by
 have hc : nPerm 74898 = 1 := by decide +kernel
 simp only [representatives,List.map_cons,contributions_cons,center_pair,hc,noncentral_total]; decide
theorem representatives_count : representatives.Nodup ∧ representatives.length = 99 ∧ (representatives.map nPerm).sum = 2575 := by decide +kernel
end Spin10InstantonComplex.WQ
