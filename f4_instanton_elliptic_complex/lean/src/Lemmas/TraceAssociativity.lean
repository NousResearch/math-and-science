import Lemmas.AlbertCore
namespace F4InstantonComplex
private noncomputable def sg (i : Fin 8) : ℝ := if i=0 then 1 else -1
private noncomputable def tc (i j k : Fin 8) : ℝ := if (fanoMul i j).2=k then (fanoMul i j).1*sg i*sg j else 0
private theorem rot (i j k : Fin 8) : tc i j k = tc j k i := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> first | rfl | norm_num [tc, sg, fanoMul, Fin.isValue]
private theorem expandDot (a b c : Octonion) : odot (omul (oconj a) (oconj b)) c = ∑ k, ∑ i, ∑ j, tc i j k * a i * b j * c k := by
  have hc (x : Octonion) (i : Fin 8) : oconj x i = sg i*x i := by by_cases h : i=0 <;> simp [oconj,sg,h]
  simp only [odot,omul, Finset.sum_mul, hc]
  apply Finset.sum_congr rfl; intro k _
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  by_cases h : (fanoMul i j).2 = k <;> simp only [tc,h,ite_true,ite_false] <;> ring
private theorem cyclic (a b c : Octonion) : odot (omul (oconj a) (oconj b)) c = odot (omul (oconj b) (oconj c)) a := by
  rw [expandDot, expandDot, Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro j _
  apply Finset.sum_congr rfl; intro k _
  rw [rot i j k]; ring
private theorem dotSlot (u v x y z : Octonion) (p q : ℝ) : odot (fun i => (1/2:ℝ)*(u i + v i + p*x i + q*y i)) z = (1/2:ℝ)*(odot u z + odot v z + p*odot x z + q*odot y z) := by
  simp only [odot,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro i _; ring
private noncomputable def tri (a b c : Octonion) := odot (omul (oconj a) (oconj b)) c
theorem trace_assoc (A X Y : Albert) : jtrace (jmul (jmul A X) Y) = jtrace (jmul X (jmul A Y)) := by
  rw [product_comm X (jmul A Y)]
  dsimp only [jtrace,jmul]
  have tr (a b c : Octonion) : odot (omul (oconj a) (oconj b)) c = tri a b c := rfl
  simp only [dotSlot, tr]
  have t1 (a b c : Octonion) : tri a b c = tri b c a := cyclic a b c
  have hd (x y : Octonion) : odot x y = odot y x := by simp only [odot,mul_comm]
  simp only [t1,hd]
  ring
end F4InstantonComplex
