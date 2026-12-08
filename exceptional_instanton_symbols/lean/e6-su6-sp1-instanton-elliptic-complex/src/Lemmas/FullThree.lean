import Lemmas.RankFastThree
namespace E6Su6Sp1InstantonComplex
open RankExterior RankBridge RankFast
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem full3_run : RankCert.rank? 200 (ids3.map fast3) = some 1480 := by decide +kernel
theorem full_three : Module.finrank ℂ C3a = 1480 := by
  apply cubic_rank (f:=200)
  exact (congrArg (RankCert.rank? 200) (List.map_congr_left (fun p _ => (fast3_eq p).symm))).trans full3_run
end E6Su6Sp1InstantonComplex
