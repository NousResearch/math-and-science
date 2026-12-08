import Lemmas.LefschetzPairOperators
namespace CartanClassicalInstantonSymbols
private def flip {q : ℕ} (i : Fin q) : CiiWord q ≃ CiiWord q where
  toFun x := Function.update x i (Equiv.swap 0 3 (x i))
  invFun x := Function.update x i (Equiv.swap 0 3 (x i))
  left_inv x := by simp
  right_inv x := by simp
private theorem adj {q} (i : Fin q) (f g : CiiWord q → ℝ) : dotProduct (ciiRaise i f) g = dotProduct f (ciiLower i g) := by
  unfold dotProduct
  rw [← (flip i).sum_comp (fun x => ciiRaise i f x * g x)]
  apply Finset.sum_congr rfl; intro x _
  by_cases h : x i=0
  · have H : Function.update x i 0 = x := h ▸ Function.update_eq_self i x
    simp [flip,ciiRaise,ciiLower,h,H]
  · have hh : Equiv.swap (0:Fin 4) 3 (x i) ≠ 3 := by
      intro he; apply h; apply (Equiv.swap (0:Fin 4) 3).injective; simpa using he
    simp [flip,ciiRaise,ciiLower,h,hh]
theorem cii_pair_adjoint {q : ℕ} (f g : CiiWord q → ℝ) : dotProduct (ciiL f) g = dotProduct f (ciiC g) := by
  classical
  simp only [ciiL, ciiC, sum_dotProduct, dotProduct_sum]
  apply Finset.sum_congr rfl; intro i _; exact adj i f g
end CartanClassicalInstantonSymbols
