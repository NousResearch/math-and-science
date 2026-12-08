import Lemmas.WalshQuarticNumericGroups
namespace Spin10InstantonComplex.WQ
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
def pairWeights : List Nat := eval% ((pairs.map wt).eraseDups)
def gWeights : List Nat := eval% weights.unzip.1.eraseDups
def slice (j : Nat) := (pairWeights.flatMap fun p => gWeights.filterMap fun v => if (p+v)/4096 = j then some (p+v) else none).eraseDups
theorem pairWeights_ok : pairWeights = (pairs.map wt).eraseDups := by decide +kernel
theorem gWeights_ok : gWeights = weights.unzip.1.eraseDups := by decide +kernel
def band (j : Nat) := ((slice j).map rp).sum
def cuts : List Nat := [8,9,10,11,12,16,17,18,19,20,24,25,26,27,28]
def keys := cuts.flatMap slice
theorem quartic_band8 : band 8 = (224,168) := by
 let xs : List Nat := eval% slice 8
 have hx : slice 8 = xs := by decide +kernel
 unfold band; rw [hx]; decide +kernel
end Spin10InstantonComplex.WQ
