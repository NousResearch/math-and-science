import Mathlib

theorem srAnisotropicDiscrim {F : Type} [Field F] [Finite F] (a b c : F) (ha : a ≠ 0) (hn : ∀ x : F, a*x^2+b*x+c ≠ 0) : b^2-4*a*c ≠ 0 := by
  intro h
  by_cases h2 : (2:F)=0
  · have H4 : (4:F)=0 := by linear_combination 2*h2
    have hb : b=0 := by simpa [H4] using h
    have inj : Function.Injective (fun x : F => x^2) := by
      intro x y he
      have H : (x-y)^2=0 := by dsimp at he; linear_combination he+(y^2-x*y)*h2
      exact sub_eq_zero.mp ((pow_eq_zero_iff (by decide : 2 ≠ 0)).mp H)
    obtain ⟨z,hz⟩ := (Finite.injective_iff_surjective.mp inj) (-c/a)
    apply hn z; dsimp at hz; rw [hz,hb]; field_simp; ring
  · apply hn (-b/(2*a)); field_simp [h2,ha]; linear_combination -h

theorem srNormSliceFiber (F K : Type) [Field F] [Fintype F] [Field K] [Fintype K] [Algebra F K] (hd : Module.finrank F K = 2) (u v : K) (hn : ∀ z : F, u+v*algebraMap F K z ≠ 0) (hv : v ≠ 0) : ∃ A B C : F, A ≠ 0 ∧ B^2-4*A*C ≠ 0 ∧ (∀ z : F, A*z^2+B*z+C ≠ 0) ∧ ∀ z : F, Algebra.norm F (u+v*algebraMap F K z) = A*z^2+B*z+C := by
  let N := Algebra.norm F (S := K)
  let σ := FiniteField.frobeniusAlgHom F K
  let φ := algebraMap F K
  have norm (z : K) : φ (N z) = z*σ z := by
    have he := FiniteField.algebraMap_norm_eq_pow_sum F K z
    simp only [hd,Finset.sum_range_succ,Finset.sum_range_zero,zero_add,pow_zero,pow_one,Nat.card_eq_fintype_card] at he
    rw [add_comm, pow_succ] at he; exact he.trans (mul_comm _ _)
  let B := N (u+v)-N u-N v
  have eqn (z : F) : N (u+v*φ z)=N v*z^2+B*z+N u := by
    apply φ.injective
    simp only [B,map_add,map_mul,map_sub,map_pow,norm,AlgHom.commutes,φ]; ring
  have A0 : N v ≠ 0 := by simpa [N] using hv
  have anis (z : F) : N v*z^2+B*z+N u ≠ 0 := by rw [←eqn]; simpa [N] using hn z
  exact ⟨N v,B,N u,A0,srAnisotropicDiscrim _ _ _ A0 anis,anis,eqn⟩
