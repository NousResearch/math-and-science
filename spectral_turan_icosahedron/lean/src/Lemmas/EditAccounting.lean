import Lemmas.IcoBase
open scoped Classical
noncomputable section
private def posEdit {n : ℕ} (G : SimpleGraph (Fin n)) (c : Fin n → Fin 3) (v w : Fin n) : ℝ := if c w=c v ∧ G.Adj v w then 1 else 0
private def negEdit {n : ℕ} (G : SimpleGraph (Fin n)) (c : Fin n → Fin 3) (v w : Fin n) : ℝ := if c w≠c v ∧ ¬G.Adj v w then 1 else 0
private def block {n : ℕ} (f : Fin n → Fin n → ℝ) (S T : Finset (Fin n)) : ℝ := ∑ v ∈ S, ∑ w ∈ T, f v w
private theorem splitBlock {n : ℕ} (f : Fin n → Fin n → ℝ) (S T : Finset (Fin n)) (h : S ⊆ T) : block f (T \ S) T + block f S T = block f T T := Finset.sum_sdiff h
private theorem splitRow {n : ℕ} (f : Fin n → Fin n → ℝ) (S T V : Finset (Fin n)) (h : S ⊆ T) : block f V (T \ S) + block f V S = block f V T := by
  unfold block; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun v _ => Finset.sum_sdiff h

theorem icoEditAccounting {n : ℕ} (G : SimpleGraph (Fin n)) (c : Fin n → Fin 3) (U R : Finset (Fin n)) (hu : U ⊆ R) : (∑ v, icoEdDeg G c v) = 2*(icoInt G c Finset.univ + icoHole G c) ∧ icoInt G c Finset.univ - icoHole G c ≤ icoInt G c (Finset.univ \ R) + (∑ v ∈ U, icoSigned G c v) + (∑ v ∈ R \ U, icoEdDeg G c v) + (R.card : ℝ)^2 := by
  let P := posEdit G c
  let H := negEdit G c
  let D (v w : Fin n) := P v w - H v w
  let W := (Finset.univ : Finset (Fin n))
  let B := W \ R
  have deg (v : Fin n) : icoEdDeg G c v = ∑ w, (P v w + H v w) := by
    unfold icoEdDeg; rw [← Finset.sum_boole]; apply Finset.sum_congr rfl; intro w _
    by_cases hc : c w = c v <;> by_cases he : G.Adj v w <;> simp [P,H,posEdit,negEdit,hc,he]
  have row (v : Fin n) : icoSigned G c v = ∑ w, D v w := by
    unfold icoSigned icoDeg icoPart; rw [show (n:ℝ) = ∑ _w : Fin n, (1:ℝ) by simp]
    simp only [← Finset.sum_boole, ← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro w _
    by_cases h : c w = c v <;> by_cases a : G.Adj v w <;> simp [D,P,H,posEdit,negEdit,h,a]
  have ip (S : Finset (Fin n)) : icoInt G c S = block P S S / 2 := by simp [icoInt,block,P,posEdit,Finset.sum_boole]
  have hol : icoHole G c = block H W W / 2 := by simp [icoHole,block,H,negEdit,W,Finset.sum_boole]
  have ds (S T : Finset (Fin n)) : block D S T = block P S T - block H S T := by simp [block,D,Finset.sum_sub_distrib]
  have symm (S T : Finset (Fin n)) : block D S T = block D T S := by
    unfold block; rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro w _; apply Finset.sum_congr rfl; intro v _
    dsimp [D,P,H,posEdit,negEdit]; rw [G.adj_comm w v]; simp only [eq_comm (a:=c w) (b:=c v)]
  constructor
  · rw [ip,hol]; simp_rw [deg,Finset.sum_add_distrib]; dsimp [block,W]; ring
  have rpart : (∑ v ∈ U, icoSigned G c v) + (∑ v ∈ R \ U, icoSigned G c v) = block D R W := by
    rw [add_comm,Finset.sum_sdiff hu]; simp [row,block,W]
  have dr : (∑ v ∈ R \ U, icoSigned G c v) ≤ ∑ v ∈ R \ U, icoEdDeg G c v := by
    apply Finset.sum_le_sum; intro v _; rw [row,deg]; apply Finset.sum_le_sum; intro w _
    have hp : 0 ≤ H v w := by dsimp [H,negEdit]; split_ifs <;> norm_num
    dsimp [D]; linarith
  have hpos : 0 ≤ block H B B := by unfold block; apply Finset.sum_nonneg; intro v _; apply Finset.sum_nonneg; intro w _; dsimp [H,negEdit]; split_ifs <;> norm_num
  have low : (-(R.card:ℝ)^2) ≤ block D R R := by
    calc
      _ = ∑ _v ∈ R, ∑ _w ∈ R, (-1:ℝ) := by simp; ring
      _ ≤ _ := by apply Finset.sum_le_sum; intro v _; apply Finset.sum_le_sum; intro w _; dsimp [D,P,H,posEdit,negEdit]; split_ifs <;> norm_num
  have sr := splitBlock D R W (Finset.subset_univ _)
  have sb := splitRow D R W B (Finset.subset_univ _)
  have sx := splitRow D R W R (Finset.subset_univ _)
  change block D B W + block D R W = block D W W at sr
  change block D B B + block D B R = block D B W at sb
  change block D R B + block D R R = block D R W at sx
  rw [symm B R] at sb
  rw [ip,hol,ip]; change block P W W / 2 - block H W W / 2 ≤ block P B B / 2 + _ + _ + _
  linarith [ds W W,ds B B,sq_nonneg (R.card:ℝ)]
