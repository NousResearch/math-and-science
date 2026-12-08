import Lemmas.Q4CertSources
namespace E6Sp4InstantonComplex.Q4Replay
/-- Ranks for the full quartic matrices, in order of even packed residue. -/
def fullRank (b : Fin 64) : ℕ := if b.val % 2 = 0 then ([1084,857,786,854,1067,884,773,870,1033,913,754,903,992,933,742,926,980,926,742,933,992,903,754,913,1033,870,773,884,1067,854,786,857] : List ℕ).getD (b.val / 2) 0 else 0
theorem fullRank_sum : (∑ b, fullRank b) = 28638 := by decide +kernel
end E6Sp4InstantonComplex.Q4Replay
