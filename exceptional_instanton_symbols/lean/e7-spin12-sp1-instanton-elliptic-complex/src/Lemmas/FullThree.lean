import Lemmas.CubicFull4
import Lemmas.CubicFull5
import Lemmas.CubicFull6
import Lemmas.CubicFull7
import Lemmas.CubicRankBase
namespace E7Spin12Sp1InstantonComplex
open CubicCert
private theorem byEight (P : Fin 8 → Prop) (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5) (h6 : P 6) (h7 : P 7) (b : Fin 8) : P b := by fin_cases b <;> assumption
theorem full_three : Module.finrank ℂ C3a = 4352 := by
  apply full_base.trans; apply (from_blocks false false _).trans (by decide)
  intro b; rw [←fastBlock_eq]
  exact byEight (fun b => RankCert.rank? 200 (fastBlock false false b) = some 544) full0 full1 full2 full3 full4 full5 full6 full7 b
end E7Spin12Sp1InstantonComplex
