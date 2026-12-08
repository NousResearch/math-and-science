import Lemmas.Q4CertSources
namespace E6Sp4InstantonComplex.Q4Replay
/-- Ranks of the clipped quartic blocks, indexed by packed weight modulo 64. -/
def deletedRanks (b : Fin 64) : ℕ := if b.val % 2 = 0 then ([1055,818,723,803,1040,840,720,817,1008,860,704,851,968,879,689,881,956,873,679,893,966,859,683,877,1004,831,697,845,1037,820,715,813] : List ℕ).getD (b.val / 2) 0 else 0
theorem deletedRanks_sum : (∑ b, deletedRanks b) = 27204 := by
  rw [← List.sum_ofFn]; decide +kernel
end E6Sp4InstantonComplex.Q4Replay
