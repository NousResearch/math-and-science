import Lemmas.AlbertCore
namespace F4InstantonComplex
private theorem cut (f : Fin 26 → ℝ) : ∑ i, f i = f 0 + f 1 + (∑ i : Fin 8, f ⟨2+i.val, by omega⟩) + (∑ i : Fin 8, f ⟨10+i.val, by omega⟩) + ∑ i : Fin 8, f ⟨18+i.val, by omega⟩ := by
  rw [Fin.sum_univ_add (a:=18) (b:=8) f, Fin.sum_univ_add (a:=10) (b:=8) (fun i => f (Fin.castAdd 8 i)), Fin.sum_univ_add (a:=2) (b:=8) (fun i => f (Fin.castAdd 8 (Fin.castAdd 8 i))), Fin.sum_univ_two]
  simp [Fin.castAdd, Fin.natAdd, Nat.add_comm]
private theorem diag (a b c d : ℝ) : (a+b/Real.sqrt 3)*(c+d/Real.sqrt 3)+(-a+b/Real.sqrt 3)*(-c+d/Real.sqrt 3)+(-2*b/Real.sqrt 3)*(-2*d/Real.sqrt 3)=2*(a*c+b*d) := by
  have hh := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  field_simp
  linear_combination (-2*b*d)*hh
theorem trace_coordinates (v w : V) : @inner ℝ V _ v w = (1/2 : ℝ)*jtrace (jmul (toAlbert v) (toAlbert w)) := by
  rw [PiLp.inner_apply]
  simp only [Real.inner_apply]
  rw [cut]
  dsimp only [jtrace,jmul,toAlbert,odot]
  linear_combination (-1/2 : ℝ) * diag (v 0) (v 1) (w 0) (w 1)
end F4InstantonComplex
