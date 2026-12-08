import Lemmas.WalshQuarticNumericHeavySorted
namespace Spin10InstantonComplex.WQ
def digits (w : Nat) := (List.range 5).map fun i => w / 8^i % 8
def nPerm (w : Nat) : Nat := 120 / ((List.range 5).map (fun i => (List.count i (digits w)).factorial)).prod
def contributions (ks : List Nat) (rs : List (Nat × Nat)) := (ks.zipWith (fun w z => (nPerm w * z.1, nPerm w * z.2)) rs).sum
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
theorem near_counts : nearKeys.Nodup ∧ nearKeys.length = 98 ∧ (nearKeys.map nPerm).sum = 2574 := by decide +kernel
theorem noncentral_total : contributions nearKeys (nearKeys.map rp) = (20608,19229) := by rw [sorted98]; decide +kernel
end Spin10InstantonComplex.WQ
