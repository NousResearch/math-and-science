import Lemmas.WalshQuarticNumericCheckpoint
namespace Spin10InstantonComplex.WQ
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
def smallReps : List Nat := [42048,41544,42120,37449,45641,42057,74304,74880,70216,74824,74896,74313]
theorem smallReps_ok : smallReps.map rp = [(1,0),(3,0),(10,6),(9,0),(10,6),(28,14),(1,0),(4,3),(4,0),(11,7),(28,24),(33,18)] := by
  unfold smallReps; simp only [List.map_cons,List.map_nil,List.cons.injEq]; repeat' apply And.intro <;> decide +kernel
ckRank repF72 42129 false, 16 5
ckRank repD57 42129 true, 16 5
ckRank repF81 74889 false, 20 5
ckRank repD66 74889 true, 20 5
def reps14 := smallReps ++ [42129,74889]
theorem reps14_ok : reps14.map rp = [(1,0),(3,0),(10,6),(9,0),(10,6),(28,14),(1,0),(4,3),(4,0),(11,7),(28,24),(33,18),(72,57),(81,66)] := by
  have h₁ : rp 42129 = (72,57) := Prod.ext repF72 repD57
  have h₂ : rp 74889 = (81,66) := Prod.ext repF81 repD66
  simp [reps14,List.map_append,smallReps_ok,h₁,h₂]
end Spin10InstantonComplex.WQ
