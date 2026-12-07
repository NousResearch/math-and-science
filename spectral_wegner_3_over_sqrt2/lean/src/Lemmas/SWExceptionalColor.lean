import Lemmas.SWDoubledEmbedding
import Lemmas.SWBlocks
open SpectralWegner3Sqrt2

-- The construction colors the full graph power, not only its retained vertices.
theorem swThreeBlocksColor {n L k : ℕ} {G : SimpleGraph (Fin n)} {h : Fin L → ℕ} (M : SWModel G L h) (hp : swPacked L h) (hL : L=3*k+2) : HasProperColoring (graphPower G k) (2*k+1) := by
  obtain ⟨f,inj,dist⟩ := swDoubledEmbedding M hp
  have ar : 2*L-1 = 3*(2*k+1) := by omega
  have div : (2*L-1)/(2*k+1) = 3 := by rw [ar, Nat.mul_div_cancel _ (by omega)]
  have cap : swF (2*L-1) (2*k+1) = 2*k+1 := by unfold swF swCd; rw [div]; omega
  obtain ⟨c, hc⟩ := swCircularBlocks (2*L-1) (2*k+1) (by omega) (by omega)
  refine ⟨fun v => (c (f v)).cast cap, ?_⟩
  intro u v eu eq
  have ds := (dist u v).trans (Nat.mul_le_mul_left 2 eu.2.2)
  exact hc _ _ (fun e => eu.1 (inj e)) (by omega) (Fin.ext (congrArg (fun z : Fin (2*k+1) => z.val) eq))

theorem swExceptionalColor {n L k : ℕ} {G : SimpleGraph (Fin n)} {h : Fin L → ℕ} (M : SWModel G L h) (hp : swPacked L h) (he : swExc k L) : swOn (graphPower G k) (swKeep M k) (2*k+1) := by
  obtain ⟨f,hf⟩ := swThreeBlocksColor (k:=k) M hp (by rcases he with h|h|h <;> omega)
  exact ⟨fun u => f u.val, fun u v huv => hf _ _ huv⟩
