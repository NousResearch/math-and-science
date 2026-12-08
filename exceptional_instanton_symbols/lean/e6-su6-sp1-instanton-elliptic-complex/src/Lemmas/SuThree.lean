import Lemmas.RankFastThree
namespace E6Su6Sp1InstantonComplex
open RankExterior RankBridge RankFast
private def ixsu (p : U × Fin 35) : U × G := (p.1,⟨p.2.val,by omega⟩)
private def idsu := (List.finRange 35).flatMap (fun g => (List.finRange 40).map (fun i => (i,g)))
private theorem suSpan : csucc (k:=2) C2s = Submodule.span ℂ (Set.range (fun p t => (val (row3 (ixsu p)) t : ℂ))) := by
  rw [C2s,succ_rows]; congr 2; funext p
  rw [row3_spec]; exact zWedge_spec p.1 (z2 (ixsu p).2)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem su3_run : RankCert.rank? 200 (idsu.map (fun p => fast3 (ixsu p))) = some 1400 := by decide +kernel
theorem su_three : Module.finrank ℂ (csucc (k:=2) C2s) = 1400 := by
  rw [suSpan,compressed (fun p => row3 (ixsu p)) idsu (by rintro ⟨i,g⟩; simp [idsu])]
  apply RankCert.table_rank (f:=200)
  exact (congrArg (RankCert.rank? 200) (List.map_congr_left (fun p _ => (fast3_eq (ixsu p)).symm))).trans su3_run
end E6Su6Sp1InstantonComplex
