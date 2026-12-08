import Lemmas.Qc693Source
namespace E7Su8InstantonComplex.QcPacked.R693
open LowRankCert
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192
set_option Elab.async false
def matPart (k : ℕ) := ((xs.drop (k*100)).take 100).map (fast false)
macro "qc693_part " n:num m:ident h:ident : command => `(section
  def $m : List Row := eval% matPart $n
  theorem $h : matPart $n = $m := by decide +kernel
  end)
qc693_part 0 p0 h0
qc693_part 1 p1 h1
qc693_part 2 p2 h2
end E7Su8InstantonComplex.QcPacked.R693
