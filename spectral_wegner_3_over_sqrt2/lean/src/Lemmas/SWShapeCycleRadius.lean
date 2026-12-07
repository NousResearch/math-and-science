import Lemmas.SWRayleigh
open SimpleGraph SpectralWegner3Sqrt2
open scoped Classical

theorem swShapeCycleRadius {n L : ℕ} (G : SimpleGraph (Fin n)) (hL : 3 ≤ L) (c : (cycleGraph L).Copy G) (r : ℝ) (hs : SpectralRadiusLe G r) : 2 ≤ r := by
  classical
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hL
  rw [Nat.add_comm] at hk
  subst L
  let C := cycleGraph (k + 3)
  let S := Finset.univ.image c.toHom
  let x (v : Fin n) : ℝ := if v ∈ S then 1 else 0
  have hx (v : Fin n) : 0 ≤ x v := by simp [x]; split <;> norm_num
  have hc (j : Fin (k+3)) : x (c.toHom j) = 1 := by simp [x,S]
  have rows (i : Fin (k+3)) : 2 ≤ ∑ v : Fin n, if G.Adj (c.toHom i) v then x v else 0 := by
    let N := (C.neighborFinset i).image c.toHom
    have cardN : N.card = 2 := by rw [Finset.card_image_of_injective _ c.injective, C.card_neighborFinset_eq_degree]; exact cycleGraph_degree_three_le
    have he (v : Fin n) (hv : v ∈ N) : (if G.Adj (c.toHom i) v then x v else 0) = 1 := by
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hv
      have a : G.Adj (c.toHom i) (c.toHom j) := c.toHom.map_rel' ((C.mem_neighborFinset i j).mp hj)
      rw [if_pos a,hc]
    calc
      (2:ℝ) = ∑ _v ∈ N, (1:ℝ) := by simp [cardN]
      _ = ∑ v ∈ N, if G.Adj (c.toHom i) v then x v else 0 := Finset.sum_congr rfl fun v hv => (he v hv).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun v _ _ => by split <;> simp [hx])
  by_contra! hr
  apply swRayleighStrict G r x hx _ _ hs
  · intro v
    by_cases h : v ∈ S
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
      rw [hc,mul_one]; exact hr.le.trans (rows i)
    · simp only [x,if_neg h,mul_zero]
      apply Finset.sum_nonneg; intro i _; split <;> positivity
  · let i : Fin (k+3) := ⟨0,by omega⟩
    exact ⟨c.toHom i,by rw [hc]; norm_num,by rw [hc,mul_one]; exact hr.trans_le (rows i)⟩
