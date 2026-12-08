import Lemmas.FrameCubicBatchA
import Lemmas.FrameCubicBatchB
import Lemmas.FrameCubicBatchC
import Lemmas.FrameCubicBatchD
import Lemmas.FrameCubicBatchE
import Lemmas.FrameCubicBatchF
import Lemmas.FrameCubicBatchG
import Lemmas.FrameCubicBatchH
import Lemmas.FrameThreeCubicTransfer
namespace F4InstantonComplex
open FrameCert
private theorem chunk {a n : ℕ} (H : ∀ i : Fin 4, cubicPackTest (a+i.val) = true) (lo : a ≤ n) (hi : n < a+4) : cubicPackTest n = true := by
  let i : Fin 4 := ⟨n-a,by omega⟩
  have e : n = a+i.val := by dsimp [i]; omega
  rw [e]; exact H i
private theorem allBlocks (h : Fin 32) : BlockCubicOK h.val := by
  apply cubicPack_sound
  by_cases a : h.val < 4
  · exact cubic_batchA ⟨h.val,a⟩
  by_cases b : h.val < 8
  · exact chunk cubic_batchB (by omega) b
  by_cases c : h.val < 12
  · exact chunk cubic_batchC (by omega) c
  by_cases d : h.val < 16
  · exact chunk cubic_batchD (by omega) d
  by_cases f : h.val < 20
  · exact chunk cubic_batchE (by omega) f
  by_cases g : h.val < 24
  · exact chunk cubic_batchF (by omega) g
  by_cases k : h.val < 28
  · exact chunk cubic_batchG (by omega) k
  exact chunk cubic_batchH (by omega) h.isLt
attribute [local irreducible] frame3 ratFrame3
theorem frame3_cubic (x : Form 3) : (32:ℝ) • frame3 (frame3 x) - frame3 (frame3 (frame3 x)) = (192:ℝ) • frame3 x :=
  frame3_cubic_transfer ratFrame3 rfl (rational_of_blocks allBlocks ratFrame3 rfl) x
end F4InstantonComplex
