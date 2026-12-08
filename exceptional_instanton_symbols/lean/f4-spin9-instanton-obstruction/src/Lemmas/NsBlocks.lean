import Lemmas.CliffSkew
import Lemmas.SpinModel
namespace F4Spin9InstantonObstruction
namespace NsBlocks
def lo (i : Fin 8) : Fin 16 := i.castLE (by decide)
def hi (i : Fin 8) : Fin 16 := i.natAdd 8
def side (b : Bool) (i : Fin 8) : Fin 16 := if b then hi i else lo i
def pp (g : Fin 36) := pairs36.getD g.val (0, 1)
def entry (g : Fin 36) (r c : Fin 16) : ℤ :=
  let a := (pp g).1; let b := (pp g).2; let k := CliffEntry.dest a r
  if c = CliffEntry.dest b k then CliffEntry.weight a r * CliffEntry.weight b k else 0
theorem entry_spec (g : Fin 36) (r c : Fin 16) : spin9Entry g r c = (entry g r c : ℝ) := by
  change ((∑ k, gamma9 (pp g).1 r k * gamma9 (pp g).2 k c : ℤ) : ℝ) = _
  rw [CliffEntry.productEntry]; rfl
def flip (r c : Fin 8) : Fin 8 := r.xor c
def sgn (r c : Fin 8) : ℤ := octLeft (flip r c) r c
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
theorem mixed_check : ∀ (g : Fin 36) (r c : Fin 8), entry g (lo r) (hi c) = sgn r c * entry g (lo (flip r c)) (hi 0) := by decide +kernel
private def coef (g : Fin 36) (b : Bool) (d : Fin 8) : ℤ := if (pp g).1 = 0 ∧ (pp g).2.val = d.val then (if b then 1 else -1) else 0
private theorem coef_spec : ∀ (g : Fin 36) (b : Bool) (d : Fin 8), (∑ u : Fin 8, octLeft d u (flip u d) * entry g (side b u) (side b (flip u d))) = 8 * coef g b d := by decide +kernel
private theorem other_spec : ∀ (g : Fin 36) (b : Bool) (r c : Fin 8), entry g (side (!b) r) (side (!b) c) = entry g (side b r) (side b c) - 2 * sgn r c * coef g b (flip r c) := by decide +kernel
theorem block_check (g : Fin 36) (b : Bool) (r c : Fin 8) : 4 * entry g (side (!b) r) (side (!b) c) = 4 * entry g (side b r) (side b c) - sgn r c * ∑ u : Fin 8, octLeft (flip r c) u (flip u (flip r c)) * entry g (side b u) (side b (flip u (flip r c))) := by
  rw [other_spec, coef_spec]; ring
end NsBlocks
end F4Spin9InstantonObstruction
