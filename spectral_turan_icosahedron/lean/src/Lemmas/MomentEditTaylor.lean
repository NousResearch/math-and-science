import Lemmas.IcoBase
open scoped Classical
noncomputable section

theorem icoEditTaylor {n : ℕ} (G : SimpleGraph (Fin n)) (c : Fin n → Fin 3) (x : Fin n → ℝ) (t : ℝ) (ht : 0 < t) : SpectralTuranIcosahedron.quadForm G x ≤ (∑ i, ∑ j, if c j ≠ c i then x i*x j else 0) + 2*(icoInt G c Finset.univ - icoHole G c) + 2*(∑ i, icoSigned G c i * (x i - 1)) + t*(icoInt G c Finset.univ + icoHole G c) + (∑ i, (x i - 1)^2)^2/(2*t) := by
  let p (i j : Fin n) : ℝ := if c j = c i ∧ G.Adj i j then 1 else 0
  let m (i j : Fin n) : ℝ := if c j ≠ c i ∧ ¬G.Adj i j then 1 else 0
  let D (i j : Fin n) := p i j - m i j
  let w (i : Fin n) := x i - 1
  have row (i : Fin n) : (∑ j, D i j) = icoSigned G c i := by
    unfold icoSigned icoDeg icoPart; rw [show (n:ℝ) = ∑ _j : Fin n, (1:ℝ) by simp]
    simp only [← Finset.sum_boole, ← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro j _
    by_cases h : c j = c i <;> by_cases a : G.Adj i j <;> simp [D,p,m,h,a]
  have sy (i j : Fin n) : D j i = D i j := by dsimp [D,p,m]; simp only [G.adj_comm j i,eq_comm (a:=c i) (b:=c j)]
  have hp : (∑ i, ∑ j, p i j) = 2*icoInt G c Finset.univ := by simp [p,icoInt,Finset.sum_boole] <;> ring
  have hm : (∑ i, ∑ j, m i j) = 2*icoHole G c := by simp [m,icoHole,Finset.sum_boole] <;> ring
  have hd : (∑ i, ∑ j, D i j) = 2*(icoInt G c Finset.univ - icoHole G c) := by simp only [D, Finset.sum_sub_distrib,hp,hm]; ring
  have h1 : (∑ i, ∑ j, D i j * w i) = ∑ i, icoSigned G c i * w i := by simp_rw [← Finset.sum_mul, row]
  have h2 : (∑ i, ∑ j, D i j * w j) = ∑ i, icoSigned G c i * w i := by rw [Finset.sum_comm]; convert h1 using 1; apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _; rw [sy j i]
  have point (i j : Fin n) : (if G.Adj i j then x i*x j else 0) = (if c j ≠ c i then x i*x j else 0) + D i j + D i j * w i + D i j * w j + D i j * (w i*w j) := by
    by_cases h : c j = c i <;> by_cases a : G.Adj i j <;> simp [D,p,m,w,h,a] <;> ring
  have tail (i j : Fin n) : D i j * (w i*w j) ≤ (p i j + m i j)*(t/2) + (w i^2*w j^2)/(2*t) := by
    have hpos : 0 < 2*t := by positivity
    rw [← sub_le_iff_le_add']; apply (le_div_iff₀ hpos).2
    by_cases h : c j = c i <;> by_cases a : G.Adj i j <;> simp [D,p,m,h,a] <;> nlinarith [sq_nonneg (w i*w j - t), sq_nonneg (w i*w j+t),sq_nonneg (w i*w j)]
  have remn := Finset.sum_le_sum (s:=Finset.univ) (fun (i : Fin n) _ => Finset.sum_le_sum (s:=Finset.univ) (fun j _ => tail i j))
  have hh : (∑ i, ∑ j, ((p i j + m i j)*(t/2) + (w i^2*w j^2)/(2*t))) = t*(icoInt G c Finset.univ + icoHole G c) + (∑ i, w i^2)^2/(2*t) := by
    simp only [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_mul, ← Finset.mul_sum, hp,hm,pow_two]; ring
  rw [hh] at remn
  unfold SpectralTuranIcosahedron.quadForm
  simp_rw [point, Finset.sum_add_distrib]; rw [hd,h1,h2]
  dsimp only [w] at *; linarith
