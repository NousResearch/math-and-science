import Lemmas.SlopeCocycle
open scoped Classical

theorem srQuadZero {F K I : Type} [Field F] [Field K] [Algebra F K] [Fintype I] [DecidableEq I] (Q : QuadraticMap F (I → F) K) (single : ∀ i, Q (Pi.single i 1) = 0) (pair : ∀ i j, Q (Pi.single i 1+Pi.single j 1)=0) (u : I → F) : Q u=0 := by
  let b := Pi.basisFun F I
  have B : ∀ x y, (Q.polarBilin x) y=0 := by
    intro x y
    apply LinearMap.BilinMap.apply_apply_mem_of_mem_span (⊥ : Submodule F K) (Set.range b) (Set.range b) Q.polarBilin _ x y
    · rw [b.span_eq]; trivial
    · rw [b.span_eq]; trivial
    · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩; simp [b,QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar,Pi.basisFun_apply,single,pair]
  have allmem : u ∈ Submodule.span F (Set.range b) := by rw [b.span_eq]; trivial
  induction allmem using Submodule.span_induction with
  | mem u hu => obtain ⟨i,rfl⟩ := hu; simpa [b,Pi.basisFun_apply] using single i
  | zero => simp
  | add v w _ _ hv hw => rw [QuadraticMap.map_add Q,hv,hw,←Q.polarBilin_apply_apply,B]; simp
  | smul a u _ hu => rw [Q.map_smul,hu,smul_zero]

def srLiftX {F : Type} [Field F] (x : Fˣ → F) (i : Fˣ) : Fin 3 → F := ![1,(i:F)⁻¹,x i]
noncomputable def srLiftY {F K : Type} [Field F] [Field K] [Algebra F K] (x t : Fˣ → F) (p : Fˣ → K) (i : Fˣ) : Fin 3 → F :=
  let c := (i:F)⁻¹
  let w := t i+2*x i*c
  ![c*x i^2-x i*w, c*Algebra.norm F (p i)-x i^2, w]
def srLiftZ {F K : Type} [Field F] [Field K] [Algebra F K] (p : Fˣ → K) (i : Fˣ) : K := (i:F)⁻¹ • p i

theorem srSingularCombinations (F K : Type) [Field F] [Fintype F] [Field K] [Fintype K] [Algebra F K] (hd : Module.finrank F K = 2) (x : Fˣ → F) (p : Fˣ → K) (hx : Function.Injective x) (ht : SRpotential F K x p) : ∃ t : Fˣ → F, ∀ u : Fˣ → F,
  dotProduct (Fintype.linearCombination F (srLiftX x) u) (Fintype.linearCombination F (srLiftY x t p) u) = Algebra.norm F (Fintype.linearCombination F (srLiftZ p) u) := by
  classical
  obtain ⟨t,he⟩ := ht
  refine ⟨t, ?_⟩
  let φ := algebraMap F K
  let σ := FiniteField.frobeniusAlgHom F K
  let N := Algebra.norm F (S := K)
  have hn (z : K) : φ (N z) = z*σ z := by
    have H := FiniteField.algebraMap_norm_eq_pow_sum F K z
    simp only [hd,Finset.sum_range_succ,Finset.sum_range_zero,zero_add,pow_zero,pow_one,Nat.card_eq_fintype_card] at H
    rw [add_comm,pow_succ] at H; exact H.trans (mul_comm _ _)
  let X := Fintype.linearCombination F (srLiftX x)
  let Y := Fintype.linearCombination F (srLiftY x t p)
  let Z := Fintype.linearCombination F (srLiftZ p)
  let L (f : (Fˣ → F) →ₗ[F] (Fin 3 → F)) (k : Fin 3) := (Algebra.linearMap F K) ∘ₗ (LinearMap.proj k ∘ₗ f)
  let Q : QuadraticMap F (Fˣ → F) K := (∑ k : Fin 3, QuadraticMap.linMulLin (L X k) (L Y k)) - QuadraticMap.linMulLin Z (σ.toLinearMap ∘ₗ Z)
  have eqQ (u : Fˣ → F) : Q u = φ (dotProduct (X u) (Y u))-Z u*σ (Z u) := by simp [Q, L, dotProduct, Fin.sum_univ_three, φ]
  have normφ (y : K) : algebraMap F K (Algebra.norm F y) = y*σ y := hn y
  have one (i : Fˣ) : Q (Pi.single i 1)=0 := by
    rw [eqQ]; simp [X,Y,Z,Fintype.linearCombination_apply_single,srLiftX,srLiftY,srLiftZ, dotProduct,Fin.sum_univ_three,Algebra.smul_def,φ,normφ,σ.commutes]; ring
  have two (i j : Fˣ) : Q (Pi.single i 1+Pi.single j 1)=0 := by
    by_cases h : i=j
    · subst j
      have eq : Pi.single i (1:F)+Pi.single i 1=(2:F) • Pi.single i (1:F) := (two_smul _ _).symm
      rw [eq,Q.map_smul,one,smul_zero]
    have heq := he i j h
    let c (a : Fˣ) := (algebraMap F K (a:F))⁻¹
    let xx (a : Fˣ) := algebraMap F K (x a)
    let tt (a : Fˣ) := algebraMap F K (t a)
    have dx : xx j-xx i ≠ 0 := sub_ne_zero.mpr (fun e => h ((hx (φ.injective e)).symm))
    have E : tt j-tt i=c i*c j/(xx j-xx i)*((p j-p i)*(σ (p j)-σ (p i)))-(xx j-xx i)*(c i+c j) := by
      simp only [Units.val_inv_eq_inv_val,map_sub,map_add,map_mul,map_div₀,map_inv₀,pow_succ,←FiniteField.frobeniusAlgHom_apply F K,map_sub] at heq
      dsimp [tt,c,xx,σ]; linear_combination heq
    have pol : (xx j-xx i)*(tt j-tt i) = c i*c j*((p j-p i)*(σ (p j)-σ (p i))) - (xx j-xx i)^2*(c i+c j) := by rw [E]; field_simp [dx]
    rw [eqQ]; simp [X,Y,Z,map_add,Fintype.linearCombination_apply_single,srLiftX,srLiftY,srLiftZ,dotProduct,Fin.sum_univ_three,Algebra.smul_def,φ,normφ,σ.commutes]
    norm_num only [map_ofNat]
    dsimp [xx,c,tt] at pol
    linear_combination -pol
  intro u
  apply φ.injective
  change φ (dotProduct (X u) (Y u)) = φ (N (Z u))
  rw [hn]; exact sub_eq_zero.mp ((eqQ u).symm.trans (srQuadZero Q one two u))
