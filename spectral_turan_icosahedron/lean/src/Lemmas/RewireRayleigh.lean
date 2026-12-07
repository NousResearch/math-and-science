import Lemmas.GoodNeighborSwitch
import Lemmas.FiniteRayleigh
open SpectralTuranIcosahedron
open scoped Classical
noncomputable section

private theorem cutRoot {n : ℕ} (H : SimpleGraph (Fin n)) (v : Fin n) (y : Fin n → ℝ) :
  quadForm H y = 2*y v*(∑ w, if H.Adj v w then y w else 0) + ∑ i ∈ Finset.univ.erase v, ∑ j ∈ Finset.univ.erase v, if H.Adj i j then y i*y j else 0 := by
  let F (i j : Fin n) := if H.Adj i j then y i*y j else 0
  let T := Finset.univ.erase v
  have split (f : Fin n → ℝ) : (∑ i, f i) = f v + ∑ i ∈ T, f i := (Finset.add_sum_erase _ _ (Finset.mem_univ _)).symm
  have row : (∑ j, F v j) = y v*(∑ w, if H.Adj v w then y w else 0) := by simp [F,Finset.mul_sum,mul_ite]
  have column : (∑ i ∈ T, F i v) = ∑ j, F v j := by
    rw [split (F v)]; simp [F,H.adj_comm _ v,mul_comm (y _) (y v)]
  change (∑ i, ∑ j, F i j) = _
  rw [split (fun i => ∑ j, F i j)]
  have off : (∑ i ∈ T, ∑ j, F i j) = (∑ i ∈ T, F i v) + ∑ i ∈ T, ∑ j ∈ T, F i j := by rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => split (F i)
  rw [off,column,row]; dsimp [T,F]; ring

theorem icoRewireRayleigh {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) (S : Finset (Fin n)) (hv : v ∉ S) (h : icoBest G) (hf : icoFree (icoRewire G v S hv)) (hr : 0 < icoRad G) (x : Fin n → ℝ) (hp : ∀ i, 0 ≤ x i) (he : ∀ i, (∑ j, if G.Adj i j then x j else 0) = icoRad G * x i) : (∑ j ∈ S, x j) ≤ icoRad G * x v := by
  let H := icoRewire G v S hv
  let W := ∑ j ∈ S, x j
  let r := icoRad G
  let t := W/r
  let y (i : Fin n) := if i = v then t else x i
  let T := Finset.univ.erase v
  have npos : 0 < n := Nat.zero_lt_of_lt v.isLt
  have gain := (icoFiniteRayleigh npos H).2 y
  have top : quadForm G x = r*normSq x := by
    unfold quadForm normSq; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; rw [show r*x i^2 = x i*(icoRad G*x i) by dsimp [r]; ring, ← he,Finset.mul_sum]; simp only [mul_ite,mul_zero]
  have bound : quadForm H y ≤ r*normSq y := gain.trans (mul_le_mul_of_nonneg_right (h.2 _ hf) (icoNormSqNonneg y))
  have off : (∑ i ∈ T, ∑ j ∈ T, if H.Adj i j then y i*y j else 0) = ∑ i ∈ T, ∑ j ∈ T, if G.Adj i j then x i*y j else 0 := by
    apply Finset.sum_congr rfl; intro i hi; apply Finset.sum_congr rfl; intro j hj; have ni := (Finset.mem_erase.mp hi).1; have nj := (Finset.mem_erase.mp hj).1; simp [H,icoRewire,y,ni,nj]
  have off' : (∑ i ∈ T, ∑ j ∈ T, if H.Adj i j then y i*y j else 0) = ∑ i ∈ T, ∑ j ∈ T, if G.Adj i j then x i*x j else 0 := by
    rw [off]; apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j hj; simp [y,(Finset.mem_erase.mp hj).1]
  have mass : (∑ w, if H.Adj v w then y w else 0) = W := by
    simp only [H,icoRewire,ite_true]; rw [Finset.sum_ite_mem]; simp only [Finset.univ_inter]; apply Finset.sum_congr rfl; intro j hj; have ne : j ≠ v := by rintro rfl; exact hv hj
    simp [y,ne]
  have norm : normSq y = normSq x + t^2 - (x v)^2 := by
    have split (f : Fin n → ℝ) : f v^2 + (∑ i ∈ T, f i^2) = normSq f := Finset.add_sum_erase Finset.univ (fun i => f i^2) (Finset.mem_univ v)
    have e : (∑ i ∈ T, y i ^ 2) = ∑ i ∈ T, x i ^ 2 := Finset.sum_congr rfl fun i hi => by simp [y,(Finset.mem_erase.mp hi).1]
    rw [← split y, ← split x, e,show y v=t by simp [y]]; ring
  rw [cutRoot,he] at top; rw [cutRoot,mass,norm] at bound; change 2*y v*W + (∑ i ∈ T, ∑ j ∈ T, if H.Adj i j then y i*y j else 0) ≤ _ at bound; rw [off',show y v=t by simp [y]] at bound
  have ht : t*r = W := div_mul_cancel₀ _ hr.ne'
  have h0 : 0 ≤ W := Finset.sum_nonneg fun i _ => hp i
  have t0 : 0 ≤ t := div_nonneg h0 hr.le
  change (2*x v*(r*x v) + (∑ i ∈ T, ∑ j ∈ T, if G.Adj i j then x i*x j else 0)) = _ at top
  have sq : r*t^2 ≤ r*(x v)^2 := by nlinarith only [bound,top,congrArg (fun z : ℝ => z*t) ht]
  have small : t ≤ x v := by by_contra! hbad; have := mul_pos (sub_pos.mpr hbad) (by linarith [hp v] : 0 < t + x v); exact (not_lt_of_ge sq) (by nlinarith [mul_pos hr this])
  calc _ = t*r := ht.symm
       _ ≤ x v*r := mul_le_mul_of_nonneg_right small hr.le
       _ = _ := mul_comm _ _
