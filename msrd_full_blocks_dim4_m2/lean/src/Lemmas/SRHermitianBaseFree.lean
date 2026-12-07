import Lemmas.HolePairBudget
open scoped Classical
noncomputable section
variable (F K : Type) [Field F] [Fintype F] [Field K] [Fintype K] [Algebra F K]
theorem srQuadNormMap (hd : Module.finrank F K=2) (x : K) : algebraMap F K (Algebra.norm F x)=x^(Fintype.card F+1) := by
  simpa [hd, Finset.sum_range_succ, Nat.card_eq_fintype_card, Nat.add_comm] using FiniteField.algebraMap_norm_eq_pow_sum F K x

def srCarrierHerm (a b : Fˣ → K) (i : Fˣ) (m n v : K) : F := Algebra.norm F (n-v*b i) - (i:F)*Algebra.norm F (m-v*a i)

theorem srHermitianBaseFree (hd : Module.finrank F K = 2) (a b : Fˣ → K) (hg : SRgood F K a b) (e : Fin 3 ↪ Fˣ) {m n v : K} (h : ∀ s, srCarrierHerm F K a b (e s) m n v = 0) : m=0 ∧ n=0 ∧ v=0 := by
  by_contra! hne
  have nz : m ≠ 0 ∨ n ≠ 0 ∨ v ≠ 0 := by tauto
  have getmark (s : Fin 3) : ∃ z : K, z^(Fintype.card F+1)=algebraMap F K (e s:F) ∧ v*(a (e s)*z+b (e s))=m*z+n := by
    have H := sub_eq_zero.mp (h s)
    change Algebra.norm F (n-v*b (e s))= (e s:F)*Algebra.norm F (m-v*a (e s)) at H
    by_cases hm : m-v*a (e s)=0
    · have hn : n-v*b (e s)=0 := by simpa [hm] using H
      obtain ⟨z,hz⟩ := FiniteField.norm_surjective F K (e s:F)
      refine ⟨z, (srQuadNormMap F K hd z).symm.trans (congrArg _ hz), ?_⟩
      linear_combination -z*hm-hn
    · let z := -(n-v*b (e s))/(m-v*a (e s))
      have hnneg (x : K) : Algebra.norm F (-x)=Algebra.norm F x := by
        rw [show -x = algebraMap F K (-1)*x by simp,map_mul,Algebra.norm_algebraMap,hd]; ring
      have hN : Algebra.norm F (m-v*a (e s)) ≠ 0 := by simpa using hm
      have hz : Algebra.norm F z = (e s:F) := by
        dsimp [z]; rw [div_eq_mul_inv,map_mul,Algebra.norm_inv,hnneg,H]; field_simp
      refine ⟨z, (srQuadNormMap F K hd z).symm.trans (congrArg _ hz), ?_⟩
      dsimp [z]; field_simp [hm]; ring
  exact hg.2 (e 0) (e 1) (e 2) (e.injective.ne (by decide)) (e.injective.ne (by decide)) (e.injective.ne (by decide)) m n v nz ⟨getmark 0,getmark 1,getmark 2⟩
