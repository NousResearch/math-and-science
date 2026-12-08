import Lemmas.PackedCentralRadix
namespace E7Spin12Sp1InstantonComplex.PackedFour.Cert
open RankCert
set_option maxRecDepth 8192
set_option maxHeartbeats 0
private def list := centralSrc.map (fast false)
private def ids : List ℕ := eval% (list.flatten.map Prod.fst).mergeSort.eraseDups
private def tab := Std.TreeMap.ofList (ids.zip (List.range ids.length))
def centralIdx (k : ℕ) := let j := tab[k]?.getD 0; if j<1500 ∧ ids.toArray[j]? = some k then j else 1500+k
theorem centralIdx_injective : Function.Injective centralIdx := by
  intro a b h; unfold centralIdx at h; dsimp only at h; split at h <;> rename_i ha <;> split at h <;> rename_i hb
  · rw [h] at ha; exact Option.some.inj (ha.2.symm.trans hb.2)
  · omega
  · omega
  · omega
end E7Spin12Sp1InstantonComplex.PackedFour.Cert
