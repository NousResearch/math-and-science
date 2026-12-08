import Lemmas.CubicSpinA
import Lemmas.CubicSpin1
import Lemmas.CubicSpin2
import Lemmas.CubicSpin3
import Lemmas.CubicSpinB
import Lemmas.CubicSpin5
import Lemmas.CubicSpin6
import Lemmas.CubicSpin7
import Lemmas.CubicRankBase
namespace E7Spin12Sp1InstantonComplex
open CubicCert
private theorem byEight (P : Fin 8 → Prop) (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5) (h6 : P 6) (h7 : P 7) (b : Fin 8) : P b := by fin_cases b <;> assumption
theorem spin_three : Module.finrank ℂ (csucc C2s) = 4224 := by
  apply spin_base.trans; apply (from_blocks false true _).trans (by decide)
  intro b; rw [←fastBlock_eq]
  apply byEight (fun b => RankCert.rank? 200 (fastBlock false true b) = some 528) spin0 spin1 spin2 spin3 _ spin5 spin6 spin7 b
  exact (congrArg (RankCert.rank? 200) (fastBlock_eq false true 4)).trans spin4
end E7Spin12Sp1InstantonComplex
