import Lemmas.CoarseScores
import Lemmas.CutEnergyBounds
import Lemmas.Perron
open scoped Classical
private theorem prodError {n : ℕ} (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i) (hs : (∑ i, x i) = n) (P : Fin n → Fin n → Prop) [DecidableRel P] : |(∑ i, ∑ j, if P i j then x i*x j else 0) - (∑ i, ∑ j, if P i j then (1:ℝ) else 0)| ≤ 2*n*(∑ i, |x i-1|) := by
  simp only [← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  have h (i j : Fin n) : |(if P i j then x i*x j else 0) - (if P i j then (1:ℝ) else 0)| ≤ x i*|x j-1|+|x i-1| := by
    by_cases h : P i j
    · simp only [h,ite_true]; rw [show x i*x j-1 = x i*(x j-1)+(x i-1) by ring]; simpa [abs_mul,abs_of_nonneg (hx i)] using abs_add_le (x i*(x j-1)) (x i-1)
    · simp only [h,ite_false,sub_self,abs_zero]; exact add_nonneg (mul_nonneg (hx i) (abs_nonneg _)) (abs_nonneg _)
  calc _ ≤ ∑ i : Fin n, ∑ j : Fin n, (x i*|x j-1|+|x i-1|) := Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => h i j)
       _ = _ := by simp [Finset.sum_add_distrib,← Finset.mul_sum,←Finset.sum_mul,hs]; ring

set_option maxHeartbeats 1200000 in
theorem icoPerronCutTransfer {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n)) (hr : (2:ℝ)*n/3 ≤ icoRad G) (ε : ℝ) (hε : 0 < ε) (hs : ∀ (x : Fin n → ℝ), (∀ v, 0 ≤ x v ∧ (n:ℝ)*x v ≤ 2) → icoMass x Finset.univ = 1 → ∃ d : Fin n → Fin 3, icoEdgeMass G x Finset.univ + icoMonoMass G x d Finset.univ ≤ 2/3 + ε) : ∃ d : Fin n → Fin 3, icoInt G d Finset.univ ≤ (ε + 4*Real.sqrt (2*ε))*(n:ℝ)^2 ∧ (2/3-4*Real.sqrt (2*ε))*(n:ℝ)^2 ≤ ∑ v, icoDeg G v := by
  obtain ⟨x,hx,sm,he⟩ := icoPerron hn G
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  let p i := x i/(n:ℝ)
  have hcap i : 0 ≤ p i ∧ (n:ℝ)*p i ≤ 2 := ⟨div_nonneg (hx i) np.le, by rw [show (n:ℝ)*p i = x i by dsimp [p];field_simp]; exact icoPerronTwo hn G x hx sm he hr i⟩
  have hp : icoMass p Finset.univ = 1 := by simp [p,icoMass,← Finset.sum_div,sm,np.ne']
  obtain ⟨c,hc⟩ := hs p hcap hp
  let V := ∑ i, (x i-1)^2
  let L := ∑ i, |x i-1|
  let A := icoEdgeMass G x Finset.univ
  let M := icoMonoMass G x c Finset.univ
  have scale (P : Fin n → Fin n → Prop) [DecidableRel P] : (∑ i, ∑ j, if P i j then x i*x j else 0) / (n:ℝ)^2 = ∑ i, ∑ j, if P i j then p i*p j else 0 := by
    simp only [Finset.sum_div]; apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _; by_cases pp : P i j <;> simp [pp,p,pow_two,div_mul_div_comm]
  have scl : (A+M)/(n:ℝ)^2 ≤ 2/3+ε := by rw [add_div,show A/(n:ℝ)^2 = _ from scale G.Adj,show M/(n:ℝ)^2 = _ from scale (fun i j => G.Adj i j ∧ c i = c j)]; exact hc
  have big := (div_le_iff₀ (sq_pos_of_pos np)).1 scl
  have var : V = (∑ i, x i^2) - n := by simp [V,sub_sq,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,sm]; ring
  have eq : A = icoRad G*((n:ℝ)+V) := by
    rw [var]; simp only [add_sub_cancel]; unfold A icoEdgeMass
    calc _ = ∑ i, x i*(icoRad G*x i) := by simp_rw [← he]; simp only [Finset.mul_sum,mul_ite,mul_zero]
         _ = _ := by simp only [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
  have v0 : 0 ≤ V := Finset.sum_nonneg fun i _ => sq_nonneg _
  have m0 : 0 ≤ M := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by split_ifs <;> first | exact mul_nonneg (hx i) (hx j) | rfl
  have lower : (2:ℝ)/3*(n:ℝ)^2 + 2*(n:ℝ)/3*V ≤ A := by nlinarith only [eq,mul_le_mul_of_nonneg_right hr (add_nonneg np.le v0)]
  have vsmall : V ≤ 2*ε*n := by apply le_of_mul_le_mul_right _ np; nlinarith only [lower,big,m0,mul_nonneg hε.le (sq_nonneg (n:ℝ))]
  have cs : L^2 ≤ n*V := by simpa [L,V] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin n => (1:ℝ)) (fun i => |x i-1|)
  have ell : L ≤ Real.sqrt (2*ε)*n := by apply le_of_pow_le_pow_left₀ (n:=2) (by decide) (by positivity); rw [mul_pow,Real.sq_sqrt (by positivity)]; nlinarith only [cs,mul_le_mul_of_nonneg_left vsmall np.le]
  have ae := (abs_le.mp (prodError x hx sm G.Adj)).2
  have me := (abs_le.mp (prodError x hx sm (fun i j => G.Adj i j ∧ c i = c j))).1
  have ad : (∑ i, ∑ j, if G.Adj i j then (1:ℝ) else 0) = ∑ i, icoDeg G i := by simp [icoDeg,Finset.sum_boole]
  have md : (∑ i, ∑ j, if G.Adj i j ∧ c i = c j then (1:ℝ) else 0) = 2*icoInt G c Finset.univ := by simp only [icoInt,←Finset.sum_boole,mul_div_cancel₀ _ (show (2:ℝ) ≠ 0 by norm_num)]; apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _; by_cases a : G.Adj i j <;> by_cases e : c i = c j <;> simp [a,e,eq_comm]
  change A - _ ≤ 2*(n:ℝ)*L at ae; change -(2*(n:ℝ)*L) ≤ M - _ at me; rw [ad] at ae; rw [md] at me
  have error := mul_le_mul_of_nonneg_left ell np.le
  refine ⟨c,?_,?_⟩ <;> nlinarith only [lower,big,ae,me,error,mul_nonneg np.le v0, mul_nonneg (Real.sqrt_nonneg (2*ε)) (sq_nonneg (n:ℝ)),mul_nonneg hε.le (sq_nonneg (n:ℝ))]
