import Lemmas.Qc693MatB
import Lemmas.Qc693MatC
import Lemmas.Qc693Valid
import Lemmas.QcSpaceRank
namespace E7Su8InstantonComplex.QcPacked.R693
open LowRankCert
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192
set_option Elab.async false
def mat := p0++p1++p2++p3++p4++p5++p6++p7++p8
theorem matrix_eq : xs.map (fast false) = mat := by
  have h : xs = (xs.take 100) ++ ((xs.drop 100).take 100) ++ ((xs.drop 200).take 100) ++ ((xs.drop 300).take 100) ++ ((xs.drop 400).take 100) ++ ((xs.drop 500).take 100) ++ ((xs.drop 600).take 100) ++ ((xs.drop 700).take 100) ++ ((xs.drop 800).take 100) := by decide +kernel
  unfold mat; rw [← h0,← h1,← h2,← h3,← h4,← h5,← h6,← h7,← h8]; unfold matPart
  conv_lhs => rw [h]
  simp only [List.map_append]; rfl
theorem block_eq : Module.finrank ℂ (qcBlock false w) = Module.finrank ℂ (space mat) := by rw [← matrix_eq]; exact block_finrank_space w xs false source_eq source_valid
end E7Su8InstantonComplex.QcPacked.R693
