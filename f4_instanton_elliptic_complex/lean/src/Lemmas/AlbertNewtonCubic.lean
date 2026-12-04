import Lemmas.AlbertCore
namespace F4InstantonComplex
private noncomputable def sd (i : Fin 8) : ℝ := if i=0 then 1 else -1
private noncomputable def tc (i j k : Fin 8) : ℝ := if (fanoMul i j).2=k then (fanoMul i j).1*sd i*sd j else 0
private theorem rot (i j k : Fin 8) : tc i j k = tc j k i := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> first | rfl | norm_num [tc, sd, fanoMul, Fin.isValue]
set_option maxHeartbeats 1200000 in
private theorem flip (i j k : Fin 8) : tc i j k = (if (fanoMul j i).2=k then sd k*(fanoMul j i).1 else 0) := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> first | rfl | norm_num [tc,sd,fanoMul,Fin.isValue]
private theorem oc_sgn (x : Octonion) (i : Fin 8) : oconj x i = sd i * x i := by by_cases h : i=0 <;> simp [oconj,sd,h]
private theorem re_two (a b : Octonion) : omul a b 0 = ∑ i, sd i * a i * b i := by
  unfold omul; apply Finset.sum_congr rfl; intro i _
  have h (j : Fin 8) : (if (fanoMul i j).2 = 0 then (fanoMul i j).1 * a i * b j else 0) = (if j=i then sd i * a i * b i else 0) := by fin_cases i <;> fin_cases j <;> norm_num [fanoMul,sd]
  simp_rw [h]; simp
private theorem dot_exp (a b c : Octonion) : odot (omul (oconj a) (oconj b)) c = ∑ k, ∑ i, ∑ j, tc i j k * a i * b j * c k := by
  simp only [odot,omul,Finset.sum_mul,oc_sgn]; apply Finset.sum_congr rfl; intro k _
  apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _
  by_cases h : (fanoMul i j).2=k <;> simp only [tc,h,ite_true,ite_false] <;> ring
private theorem rtri (a b c : Octonion) : odot (omul (oconj a) (oconj b)) c = omul (omul b a) c 0 := by
  rw [dot_exp,re_two]; simp only [omul, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl; intro k _
  rw [Finset.sum_comm (f := fun i j => sd k * (if (fanoMul i j).2 = k then (fanoMul i j).1*b i*a j else 0) * c k)]
  apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _
  rw [flip]; split_ifs <;> ring
private theorem cyc (a b c : Octonion) : odot (omul (oconj a) (oconj b)) c = odot (omul (oconj b) (oconj c)) a := by
  rw [dot_exp,dot_exp,Finset.sum_comm]; apply Finset.sum_congr rfl; intro i _
  rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro j _; apply Finset.sum_congr rfl; intro k _
  rw [rot]; ring
private theorem dot_sq (u x : Octonion) (d : ℝ) : odot (fun i => (1/2:ℝ)*(u i + u i + d*x i + d*x i)) x = odot u x + d * odot x x := by
  simp only [odot,Finset.mul_sum,←Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro i _; ring
theorem albert_newton_cubic (X : Albert) : 6*jdet X = (jtrace X)^3 - 3*jtrace X*jtrace (jmul X X) + 2*jtrace (jmul (jmul X X) X) := by
  dsimp only [jtrace,jdet,jmul]; simp only [dot_sq]
  have h1 := cyc X.z X.y X.x; have h2 := cyc X.y X.x X.z; have h3 := rtri X.x X.z X.y
  linear_combination (-4)*h1 + (-8)*h2 + (-12)*h3
end F4InstantonComplex
