import Lemmas.AlbertCoordinateMaps
namespace E6InstantonComplex
noncomputable section
private def cycPos (i j : Fin 8) : Bool := i == 0 || j == 0 || [(1,2),(2,3),(3,1),(1,4),(4,5),(5,1),(1,7),(7,6),(6,1),(2,4),(4,6),(6,2),(2,5),(5,7),(7,2),(3,4),(4,7),(7,3),(3,6),(6,5),(5,3)].contains (i,j)
private def sg (i j : Fin 8) : ℤ := if cycPos i j then 1 else -1
private def bs (i : Fin 8) : ℤ := if i=0 then 1 else -1
private def tri (i j k : Fin 8) : ℤ := if (fanoMul i j).2 = k then sg i j * bs i * bs j else 0
private lemma tri_rot : ∀ i j k, tri i j k = tri j k i := by decide +kernel
private lemma fano_sg (i j : Fin 8) : (fanoMul i j).1 = (sg i j : ℤ) := by
  trans (if cycPos i j then (1:ℝ) else -1)
  · fin_cases i <;> fin_cases j <;> rfl
  · unfold sg; split <;> norm_num
private lemma bar_formula (a : Octonion) (i : Fin 8) : oconj a i = (bs i : ℝ) * a i := by by_cases h : i=0 <;> simp [oconj,bs,h]
private lemma sumrot {I : Type*} [Fintype I] (f : I → I → I → ℝ) : ∑ i, ∑ j, ∑ k, f i j k = ∑ j, ∑ k, ∑ i, f i j k := by rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro j _; rw [Finset.sum_comm]
private lemma oct_triexp (a b c : Octonion) : odot (omul (oconj a) (oconj b)) c = ∑ k, ∑ i, ∑ j, (tri i j k : ℝ) * a i * b j * c k := by
  unfold odot omul
  simp only [Finset.sum_mul,bar_formula]
  apply Finset.sum_congr rfl; intro k _; apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _
  unfold tri; split <;> simp only [fano_sg,Int.cast_mul,Int.cast_zero] <;> ring
private def ot (a b c : Octonion) := odot (omul (oconj a) (oconj b)) c
private lemma ot_rot (a b c : Octonion) : ot a b c = ot b c a := by
  unfold ot; rw [oct_triexp,oct_triexp,sumrot]
  apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _; apply Finset.sum_congr rfl; intro k _
  rw [tri_rot]; ring
private lemma od_comm (a b : Octonion) : odot a b = odot b a := by simp [odot,mul_comm]
private lemma inner_exp (A B : Albert) : jinner A B = (A.a*B.a+A.b*B.b+A.c*B.c)/2 + odot A.x B.x + odot A.y B.y + odot A.z B.z := by simp only [jinner,jtrace,jmul]; ring
private lemma vecdot (a b c d e f g : Octonion) (p q : ℝ) : odot (fun i => (1/2:ℝ)*(omul (oconj a) (oconj b) i+omul (oconj c) (oconj d) i+p*e i+q*f i)) g = (ot a b g + ot c d g + p * odot e g + q * odot f g)/2 := by
  unfold ot odot; simp only [Finset.mul_sum, div_eq_mul_inv, Finset.sum_mul,Finset.sum_add_distrib, add_mul, mul_add]; ring_nf
theorem albertTraceAssoc (A B C : Albert) : jinner (jmul A B) C = jinner A (jmul B C) := by
  rw [jinner_comm A]
  simp only [inner_exp,jmul,vecdot]
  simp only [od_comm,ot_rot]
  ring
end
end E6InstantonComplex
