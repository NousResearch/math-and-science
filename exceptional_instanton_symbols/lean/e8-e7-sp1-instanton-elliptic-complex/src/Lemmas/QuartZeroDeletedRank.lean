import Lemmas.QuartZeroDeletedB
import Lemmas.QuartZeroDeletedC
import Lemmas.QuartZeroDeletedD
import Lemmas.QuartZeroDeletedE
import Lemmas.QuartZeroDeletedF
import Lemmas.QuartZeroDeletedG
import Lemmas.QuartZeroDeletedH
import Lemmas.QuartZeroDeletedGap
namespace E8E7Sp1InstantonComplex.Replay.QuartNum.ZeroDeleted
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
attribute [local irreducible] band
private theorem allRows (i : Fin 1785) : S i.val = true := by
  have hi := i.isLt
  by_cases h : i.val < 128; exact bandH first (by omega) (by omega)
  by_cases h : i.val < 256; exact bandH b1 (by omega) (by omega)
  by_cases h : i.val < 384; exact bandH b2 (by omega) (by omega)
  by_cases h : i.val < 512; exact bandH b3 (by omega) (by omega)
  by_cases h : i.val < 640; exact bandH b4 (by omega) (by omega)
  by_cases h : i.val < 768; exact bandH b5 (by omega) (by omega)
  by_cases h : i.val < 896; exact bandH b6 (by omega) (by omega)
  by_cases h : i.val < 1024; exact bandH b7 (by omega) (by omega)
  by_cases h : i.val < 1152; exact bandH b8 (by omega) (by omega)
  by_cases h : i.val < 1280; exact bandH b9 (by omega) (by omega)
  by_cases h : i.val < 1408; exact bandH b10 (by omega) (by omega)
  by_cases h : i.val < 1536; exact bandH b11 (by omega) (by omega)
  by_cases h : i.val < 1664; exact bandH b12 (by omega) (by omega)
  exact bandH b13 (by omega) (by omega)
theorem lower : 1785 ≤ Module.finrank ℂ (Sparse.space (quartBlock true 13619756937612)) := by
  apply Ternary.lower (ids:=cert.1) (q:=Ternary.func cert.2 1785 4093); intro i
  rw [← Ternary.testS_eq]; exact allRows i
theorem rank_of_full (h : Module.finrank ℂ (Sparse.space (quartBlock false 13619756937612)) = 1820) : Module.finrank ℂ (Sparse.space (quartBlock true 13619756937612)) = 1785 := LowDel.central_of_lower (r:=h) lower
end E8E7Sp1InstantonComplex.Replay.QuartNum.ZeroDeleted
