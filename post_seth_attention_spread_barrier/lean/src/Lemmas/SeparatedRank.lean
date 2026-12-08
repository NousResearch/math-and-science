import Mathlib
private def sbPacked {i l h : ℕ} (hi : i ≤ h) (g : Fin i → Fin l) : Sym (Option (Fin l)) h :=
  ⟨Finset.univ.val.map (fun j => some (g j)) + Multiset.replicate (h-i) none, by simp; omega⟩
private noncomputable def sbMono {U M : Type} {l h : ℕ} (A : M → U → Fin l → ℝ) (s : M × Sym (Option (Fin l)) h) (u : U) : ℝ :=
  (s.2.val.map (fun o => o.elim 1 (A s.1 u))).prod
private theorem sbMono_packed {U M : Type} {i l h : ℕ} (A : M → U → Fin l → ℝ) (μ : M) (hi : i ≤ h) (g : Fin i → Fin l) (u : U) : sbMono A (μ, sbPacked hi g) u = ∏ j, A μ u (g j) := by
  simp [sbMono, sbPacked, Finset.prod_eq_multiset_prod, Function.comp_def]
theorem sb_polynomial_rank {U V M : Type} [Fintype U] [Fintype V] [Fintype M] {l h : ℕ} (A : M → U → Fin l → ℝ) (B : M → V → Fin l → ℝ) (Q : Polynomial ℝ) (hQ : Q.natDegree ≤ h) : Matrix.rank (fun u v => ∑ μ, Q.eval (∑ i, A μ u i * B μ v i) : Matrix U V ℝ) ≤ Fintype.card M * (l+h).choose h := by
  classical
  let gen := @sbMono U M l h A
  let L := Submodule.span ℝ (Set.range gen)
  have hpow (μ : M) (v : V) (i : ℕ) (hi : i ≤ h) : (fun u => (∑ j, A μ u j * B μ v j)^i) ∈ L := by
    have heq : (fun u => (∑ j, A μ u j * B μ v j)^i) = ∑ g : Fin i → Fin l, (∏ j, B μ v (g j)) • gen (μ, sbPacked hi g) := by
      funext u
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, gen, sbMono_packed]
      have he := Fintype.prod_sum (fun (_ : Fin i) (j : Fin l) => A μ u j * B μ v j)
      simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.prod_mul_distrib, mul_comm] using he
    rw [heq]
    apply L.sum_mem; intro g _
    exact L.smul_mem _ (Submodule.subset_span (Set.mem_range_self _))
  have hcol (v : V) : (fun u => ∑ μ, Q.eval (∑ j, A μ u j * B μ v j)) ∈ L := by
    have heq : (fun u => ∑ μ, Q.eval (∑ j, A μ u j * B μ v j)) = ∑ μ, ∑ i ∈ Finset.range (h+1), Q.coeff i • (fun u => (∑ j, A μ u j * B μ v j)^i) := by
      funext u; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Polynomial.eval_eq_sum_range' (show Q.natDegree < h+1 by omega)]
    rw [heq]; apply L.sum_mem; intro μ _; apply L.sum_mem; intro i hi
    exact L.smul_mem _ (hpow μ v i (by simp at hi; omega))
  let S : Matrix U V ℝ := fun u v => ∑ μ, Q.eval (∑ j, A μ u j * B μ v j)
  change S.rank ≤ _
  rw [Matrix.rank_eq_finrank_span_cols S]
  calc _ ≤ Module.finrank ℝ L := Submodule.finrank_mono (Submodule.span_le.mpr (by rintro _ ⟨v,rfl⟩; exact hcol v))
       _ ≤ Fintype.card (M × Sym (Option (Fin l)) h) := finrank_range_le_card gen
       _ = _ := by rw [Fintype.card_prod, Sym.card_sym_eq_choose, Fintype.card_option, Fintype.card_fin]; congr 2; omega
