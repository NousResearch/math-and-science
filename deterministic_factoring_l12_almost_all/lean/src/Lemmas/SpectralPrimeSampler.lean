import Lemmas.SamplerFourier
import Lemmas.PrimeTent
namespace V7
noncomputable section
/-- The actual, finite prime-index set appearing in `Spectral`. -/
def samplerPrimes (Y : ℝ) := (Finset.range (Nat.ceil (Real.exp 1*Y)+1)).filter (fun r => r.Prime ∧ Odd r)
def samplerErr (K Y : ℝ) (M : ℕ) := K*(Real.sqrt Y)⁻¹*(Real.log Y)^2*Real.log ((M:ℝ)*3)
private def extendChar {M : ℕ} (χ : AddChar (Additive (ZMod M)ˣ) ℂ) : DirichletCharacter ℂ M :=
  let f : (ZMod M)ˣ →* ℂ := { toFun := fun z => χ (Additive.ofMul z), map_one' := χ.map_zero_eq_one, map_mul' := fun z t => χ.map_add_eq_mul (Additive.ofMul z) (Additive.ofMul t) }
  MulChar.ofUnitHom f.toHomUnits
private theorem extendChar_unit {M : ℕ} (χ : AddChar (Additive (ZMod M)ˣ) ℂ) (z : (ZMod M)ˣ) : extendChar χ z = χ (Additive.ofMul z) := by unfold extendChar;rw [MulChar.ofUnitHom_coe];rfl
private theorem extendChar_ne {M : ℕ} (χ : AddChar (Additive (ZMod M)ˣ) ℂ) (hc : χ ≠ 0) : extendChar χ ≠ 1 := by
  intro h;obtain ⟨g,hg⟩ := AddChar.ne_zero_iff.mp hc;apply hg
  change χ (Additive.ofMul (Additive.toMul g)) = _
  rw [← extendChar_unit,h,MulChar.one_apply_coe]
theorem spectralPrimeSampler (hs : Spectral) : ∃ K : ℝ, 0<K ∧ ∀ (Y : ℝ) (M : ℕ) [NeZero M], M ≠ 1 → Real.exp 4 ≤ Y → samplerErr K Y 1 ≤ 1/2 →
  ∀ (B T : Finset (ZMod M)ˣ), B.Nonempty → (∀ r ∈ samplerPrimes Y, r.Coprime M) → (∀ z ∈ T, ∀ r ∈ samplerPrimes Y, ∀ u : (ZMod M)ˣ, (u : ZMod M) = r → u*z ∉ B) →
    (T.card:ℝ)*((B.card:ℝ)/Fintype.card (ZMod M)ˣ) ≤ (Fintype.card (ZMod M)ˣ:ℝ)*(2*samplerErr K Y M)^2*(1-(B.card:ℝ)/Fintype.card (ZMod M)ˣ) := by
  classical
  obtain ⟨K,hK,H⟩ := hs
  refine ⟨K,hK,?_⟩; intro Y M _ hm hY hsmall B T hB hcop hmiss
  let S := samplerPrimes Y
  let W := ∑ r ∈ S,weight Y r
  have atZero (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (hc : q=1 ∨ χ≠1) : ‖(∑ r ∈ S,(weight Y r:ℂ)*χ (r:ZMod q))-(if q=1 then 1 else 0)‖ ≤ samplerErr K Y q := by
    simpa [S,samplerPrimes,tent,samplerErr] using H q χ hc Y 0 hY
  have unitOne (r : ℕ) : (1:DirichletCharacter ℂ 1) (r:ZMod 1)=1 := by rw [Subsingleton.elim (r:ZMod 1) 1,map_one]
  have mass := atZero 1 1 (Or.inl rfl)
  simp only [unitOne,mul_one,ite_true,← Complex.ofReal_sum] at mass
  change ‖(W:ℂ)-1‖ ≤ _ at mass
  rw [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at mass
  have hw : 1/2 ≤ W := by linarith [(abs_le.mp mass).1]
  have hp : 0<W := by linarith
  let u (r : ℕ) : (ZMod M)ˣ := if h : r.Coprime M then ZMod.unitOfCoprime r h else 1
  have hu (r : ℕ) (hr : r∈S) : (u r : ZMod M) = r := by dsimp only [u];rw [dite_eq_left (hcop r hr),ZMod.coe_unitOfCoprime]
  let w (r : ℕ) := weight Y r/W
  have hw1 : ∑ r ∈ S, w r = 1 := by simp only [w,← Finset.sum_div];exact div_self hp.ne'
  have hspec (χ : AddChar (Additive (ZMod M)ˣ) ℂ) (hc : χ ≠ 0) : ‖∑ r ∈ S, (w r:ℂ)*χ (Additive.ofMul (u r))‖ ≤ 2*samplerErr K Y M := by
    have bound := atZero M (extendChar χ) (Or.inr (extendChar_ne χ hc))
    simp only [ite_eq_right hm,sub_zero] at bound
    have eq1 : ∑ r ∈ S, (w r:ℂ)*χ (Additive.ofMul (u r)) = (∑ r ∈ S,(weight Y r:ℂ)*extendChar χ (r:ZMod M))/(W:ℂ) := by
      rw [Finset.sum_div];apply Finset.sum_congr rfl;intro r hr;rw [← hu r hr,extendChar_unit];simp only [w,Complex.ofReal_div];ring
    rw [eq1,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]
    apply (div_le_iff₀ hp).mpr
    have he := (norm_nonneg _).trans bound
    nlinarith [mul_nonneg he (sub_nonneg.mpr hw)]
  have Hfinal := samplerFourier (G := Additive (ZMod M)ˣ) S w (fun r => Additive.ofMul (u r)) _ B T hB hw1 hspec (fun z hz r hr => hmiss z hz r hr (u r) (hu r hr))
  simp only [← Nat.card_eq_fintype_card] at Hfinal ⊢
  exact Hfinal
end
end V7
