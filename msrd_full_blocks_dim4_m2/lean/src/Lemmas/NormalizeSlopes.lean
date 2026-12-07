import Lemmas.FrobeniusGraphs
import Lemmas.CoveredCenters

private theorem srNormPow {F K : Type} [Field F] [Fintype F] [Field K] [Fintype K] [Algebra F K] (hd : Module.finrank F K = 2) (x : K) : algebraMap F K (Algebra.norm F x) = x^(Fintype.card F+1) := by
  rw [FiniteField.algebraMap_norm_eq_pow_sum, hd]; simp [Finset.sum_range_succ,Nat.card_eq_fintype_card,add_comm]

theorem srNormalizeSlopes (F K I : Type) [Field F] [Fintype F] [Field K] [Fintype K] [Algebra F K] [Fintype I] (hd : Module.finrank F K = 2) (hc : Fintype.card I = Fintype.card F-1) (f : I → K →ₗ[F] K) (hn : ∀ i x, x ≠ 0 → f i x ≠ 0) (cover : ∀ z : K, z ≠ 0 → ∃ i x, x ≠ 0 ∧ f i x = z*x) : ∃ (e : I ≃ Fˣ) (a : I → K), (∀ i x, f i x = a i*x^(Fintype.card F)) ∧ (∀ i, algebraMap F K (e i : F) = (a i)^(Fintype.card F+1)) ∧ (∀ i z, z^(Fintype.card F+1) = algebraMap F K (e i : F) ↔ ∃ x : K, x ≠ 0 ∧ f i x = z*x) := by
  classical
  let q := Fintype.card F
  choose a b hf using fun i => srFrobGraph F K hd (f i)
  have norm (x : K) : algebraMap F K (Algebra.norm F x) = x^(q+1) := srNormPow hd x
  have hrad (i : I) (z x : K) (hx : x ≠ 0) (eq : f i x = z*x) : (z-b i)^(q+1) = (a i)^(q+1) := by
    have H : (z-b i)*x = a i*x^q := by rw [hf] at eq; dsimp [q]; linear_combination -eq
    have HS : (x^q)^(q+1) = x^(q+1) := by
      rw [←pow_mul, Nat.mul_comm q, pow_mul, ←norm, ←map_pow]; congr 1; exact FiniteField.pow_card _
    have hpow := congrArg (fun y : K => y^(q+1)) H
    simp only [mul_pow,HS] at hpow
    exact mul_right_cancel₀ (pow_ne_zero _ hx) hpow
  let g : Fin (q-1) ≃ I := Fintype.equivOfCardEq (by simpa [q] using hc.symm)
  have cb := srCoveredCenters F K hd (b ∘ g) (fun j => (a (g j))^(q+1)) (by
    intro z hz; obtain ⟨i,x,hx,he⟩ := cover z hz; obtain ⟨j,rfl⟩ := g.surjective i; exact ⟨j, hrad _ _ _ hx he⟩)
  have bz (i : I) : b i = 0 := by obtain ⟨j,rfl⟩ := g.surjective i; exact cb j
  have he (i : I) (x : K) : f i x = a i*x^q := by simpa [bz] using hf i x
  have an (i : I) : a i ≠ 0 := by simpa [he] using hn i 1 one_ne_zero
  let R (i : I) : Fˣ := Units.mk0 (Algebra.norm F (a i)) (Algebra.norm_ne_zero_iff.mpr (an i))
  have radius (i : I) : algebraMap F K (R i : F) = (a i)^(q+1) := norm _
  have on (i : I) (z x : K) (hx : x ≠ 0) (eq : f i x=z*x) : z^(q+1) = algebraMap F K (R i : F) := by simpa [radius,bz] using hrad i z x hx eq
  have sur : Function.Surjective R := by
    intro r; obtain ⟨z,hz⟩ := FiniteField.unitsMap_norm_surjective F K r
    obtain ⟨i,x,hx,eq⟩ := cover z z.ne_zero
    use i; apply Units.ext; apply (algebraMap F K).injective
    rw [←on i z x hx eq, ←norm]; exact congrArg (fun t : Fˣ => algebraMap F K (t : F)) hz
  let e := Equiv.ofBijective R ((Fintype.bijective_iff_surjective_and_card _).2 ⟨sur,by simpa [Fintype.card_units] using hc⟩)
  refine ⟨e,a,he,radius,fun i z => ⟨?_,?_⟩⟩
  · intro eq
    have hz : z ≠ 0 := by
      rintro rfl; apply (Units.ne_zero (e i)); apply (algebraMap F K).injective; simpa using eq.symm
    obtain ⟨j,x,hx,hej⟩ := cover z hz
    have hij : e j = e i := Units.ext ((algebraMap F K).injective ((on j z x hx hej).symm.trans eq))
    cases e.injective hij; exact ⟨x,hx,hej⟩
  · rintro ⟨x,hx,eq⟩; exact on _ _ _ hx eq
