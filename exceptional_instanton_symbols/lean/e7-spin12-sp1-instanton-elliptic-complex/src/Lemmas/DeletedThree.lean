import Lemmas.CubicDel4
import Lemmas.CubicDel5
import Lemmas.CubicDel6
import Lemmas.CubicDel7
import Lemmas.CubicRankBase
namespace E7Spin12Sp1InstantonComplex
open CubicCert
private theorem byEight (P : Fin 8 → Prop) (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5) (h6 : P 6) (h7 : P 7) (b : Fin 8) : P b := by fin_cases b <;> assumption
theorem deleted_three : Module.finrank ℂ (C3a.map (erase 0)) = 4283 := by
  apply del_base.trans; apply (from_blocks true false _).trans (by decide)
  intro b; rw [←fastBlock_eq]
  exact byEight (fun b => RankCert.rank? 200 (fastBlock true false b) = some (expected true false b)) del0 del1 del2 del3 del4 del5 del6 del7 b
end E7Spin12Sp1InstantonComplex
