import Lemmas.SingularCombinations
open scoped Classical

theorem srThreeMap {F M : Type} [Field F] [AddCommGroup M] [Module F M] (f : (Fin 3 → F) →ₗ[F] M) (u : Fin 3 → F) : f u = u 0 • f (Pi.single 0 1) + u 1 • f (Pi.single 1 1) + u 2 • f (Pi.single 2 1) := by
  conv_lhs => rw [←(Pi.basisFun F (Fin 3)).sum_repr u]
  simp [Fin.sum_univ_three,Pi.basisFun_apply]

theorem srRankLift (F K : Type) [Field F] [Fintype F] [Field K] [Algebra F K] (x : Fˣ → F) (p : Fˣ → K) (hp : ¬SRflat F K p) (f : (Fin 3 → F) →ₗ[F] K) (hf : ∀ i, f (srLiftX x i)=srLiftZ p i) : Function.Surjective (Fintype.linearCombination F (srLiftX x)) := by
  classical
  let X := Fintype.linearCombination F (srLiftX x)
  let φ := algebraMap F K
  let A (j : Fin 3) := f (Pi.single j 1)
  have P (i : Fˣ) : p i=A 1+φ (i:F)*(A 0+φ (x i)*A 2) := by
    have H := hf i
    rw [srThreeMap f] at H
    simp [srLiftX,srLiftZ,Algebra.smul_def,A,φ] at H ⊢
    field_simp at H; linear_combination -H
  by_contra h
  have bad : X.range ≠ ⊤ := fun e => h (LinearMap.range_eq_top.mp e)
  obtain ⟨l,hl,nl⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (fun e => bad (Submodule.dualAnnihilator_eq_bot_iff.mp e))
  let d (j : Fin 3) := l (Pi.single j 1)
  have R (i : Fˣ) : d 0+(i:F)⁻¹*d 1+x i*d 2=0 := by
    have mem : srLiftX x i ∈ X.range := ⟨Pi.single i 1,by simp [X,Fintype.linearCombination_apply_single]⟩
    have H := (Submodule.mem_dualAnnihilator l).mp hl _ mem
    rw [srThreeMap l] at H
    simpa [srLiftX,d] using H
  by_cases nz : d 2=0
  · have R' (i : Fˣ) : (i:F)*d 0 +d 1=0 := by have H := R i; rw [nz,mul_zero,add_zero] at H; field_simp at H; linear_combination H
    by_cases hz : d 0=0
    · have h1 : d 1=0 := by simpa [hz] using R' 1
      apply nl; apply LinearMap.ext; intro u; change l u=0; rw [srThreeMap]; change u 0*d 0+u 1*d 1+u 2*d 2=0; simp [hz,h1,nz]
    · apply hp; refine ⟨p 1,0,fun i => ⟨0,?_⟩⟩
      have R1 : d 0+d 1=0 := by simpa using R' 1
      have ei : (i:F)=1 := by apply mul_right_cancel₀ hz; linear_combination R' i - R1
      have HH : i=1 := Units.ext ei
      simp [HH]
  · apply hp
    refine ⟨A 1-φ (d 1/d 2)*A 2, A 0-φ (d 0/d 2)*A 2, fun i => ⟨(i:F),?_⟩⟩
    have H := R i
    have eq : x i=-(d 0+(i:F)⁻¹*d 1)/d 2 := by apply (eq_div_iff nz).mpr; linear_combination H
    rw [P,eq]; simp only [map_div₀,map_neg,map_add,map_mul,map_inv₀]
    change _ = _ + _ * φ (i:F)
    field_simp [show φ (i:F) ≠ 0 by simp [φ],show φ (d 2) ≠ 0 by simpa [φ] using nz]; ring
