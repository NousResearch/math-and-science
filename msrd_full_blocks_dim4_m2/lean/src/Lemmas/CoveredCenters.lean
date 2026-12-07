import Lemmas.NormPartition
open Polynomial

theorem srCoveredCenters (F K : Type) [Field F] [Fintype F] [Field K] [Fintype K] [Algebra F K] (hd : Module.finrank F K = 2) (b v : Fin (Fintype.card F-1) → K) (hc : ∀ z : K, z ≠ 0 → ∃ i, (z-b i)^(Fintype.card F+1) = v i) : ∀ i, b i=0 := by
  classical
  let q := Fintype.card F
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hcK : Fintype.card K = q^2 := (Module.card_eq_pow_finrank (K := F) (V := K)).trans (by rw [hd])
  let σ := FiniteField.frobeniusAlgHom F K
  let g (i : Fin (q-1)) : K[X] := 1 - C (b i)*X + X^q*(C (-(b i)^q)+C ((b i)^(q+1)-v i)*X)
  apply srNormCenters hq b (fun i => -(b i)^q) (fun i => (b i)^(q+1)-v i)
  change ∏ i, g i = 1-X^(q^2-1)
  apply sub_eq_zero.mp
  apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (f := id) Function.injective_id
  · intro y
    change (Polynomial.eval y _ = 0)
    rw [eval_sub,eval_prod]
    by_cases hz : y=0
    · subst y
      have hq0 : q ≠ 0 := by omega
      have hq2 : q^2-1 ≠ 0 := by have := Nat.mul_le_mul_right q hq; rw [sq]; omega
      simp [g,hq0,hq2]
    obtain ⟨i,hi⟩ := hc y⁻¹ (inv_ne_zero hz)
    have he : (1-b i*y)^(q+1) = v i*y^(q+1) := by
      rw [←hi, ←mul_pow]; congr 1; field_simp
    have H : (1-b i*y)^q = 1-(b i)^q*y^q := by
      change σ (1-b i*y)=1-σ (b i)*σ y
      simp
    have hz' : (g i).eval y=0 := by
      simp [g]; rw [pow_succ,H,pow_succ] at he; rw [pow_succ]; linear_combination he
    rw [Finset.prod_eq_zero (Finset.mem_univ i) hz']
    simp [←hcK, FiniteField.pow_card_sub_one_eq_one y hz]
  · have hg (i : Fin (q-1)) : (g i).natDegree ≤ q+1 := by dsimp [g]; compute_degree!
    have hprod := (Polynomial.natDegree_prod_le Finset.univ g).trans (Finset.sum_le_sum (fun i _ => hg i))
    have hd' : ((1-X^(q^2-1)) : K[X]).natDegree ≤ q^2-1 := by compute_degree!
    have hm : (q-1)*(q+1) < q^2 := by obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show 1 ≤ q by omega); rw [hk]; simp; nlinarith
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hprod
    exact (Polynomial.natDegree_sub_le _ _).trans_lt (max_lt (by omega) (by rw [hcK]; have := pow_pos (by omega : 0 < q) 2; omega))
