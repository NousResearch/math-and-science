import Lemmas.SWBase
namespace SWShortGeom

def jump {L : ℕ} (i : Fin L) (a : ℕ) : ℕ := if i.val + a < L then i.val + a else i.val + a - L

theorem jump_lt {L : ℕ} (i : Fin L) {a : ℕ} (ha : a ≤ L/2) : jump i a < L := by
  have := i.isLt
  unfold jump; split <;> omega

theorem jump_dist {L : ℕ} (i : Fin L) {a : ℕ} (ha : a ≤ L/2) : swCirc L i.val (jump i a) = a := by
  have := i.isLt
  unfold jump swCirc; split <;> omega

theorem jump_eq_gap {L : ℕ} {i j : Fin L} {a b : ℕ} (ha : a ≤ L/2) (hb : b ≤ L/2) (e : jump i a = jump j b) : swCirc L i.val j.val ≤ a-b+(b-a) := by
  have := i.isLt; have := j.isLt
  unfold jump at e; split at e <;> split at e <;> unfold swCirc <;> omega

end SWShortGeom

theorem swShortAntipodes {L : ℕ} (i j m : Fin L) (a b : ℕ) (hj : L/2 < swCirc L i.val j.val + a) (hm : L/2 < swCirc L i.val m.val + b) : swCirc L j.val m.val ≤ a+b := by
  have := i.isLt; have := j.isLt; have := m.isLt
  unfold swCirc at *
  omega
