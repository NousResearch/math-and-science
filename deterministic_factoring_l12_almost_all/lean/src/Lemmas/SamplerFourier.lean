import Lemmas.FloorMixing
namespace V7
noncomputable section
open ComplexConjugate
variable {G : Type*} [Fintype G] [AddCommGroup G]
private def FT (f : G → ℝ) (χ : AddChar G ℂ) : ℂ := ∑ x, (f x:ℂ)*χ x
private theorem ftEnergy (f : G → ℝ) : ∑ χ : AddChar G ℂ, ‖FT f χ‖^2 = (Fintype.card G:ℝ)*∑ x, (f x)^2 := by
  classical
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_sum]
  have expd (χ : AddChar G ℂ) : ((‖FT f χ‖^2 : ℝ):ℂ) = ∑ x : G, ∑ y : G, ((f x:ℂ)*f y)*χ (x-y) := by
    rw [Complex.sq_norm,← Complex.mul_conj]
    unfold FT
    rw [map_sum,Finset.sum_mul]; apply Finset.sum_congr rfl;intro x _
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro y _
    rw [map_mul,Complex.conj_ofReal,sub_eq_add_neg,χ.map_add_eq_mul,χ.map_neg_eq_conj];ring
  simp only [expd]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (AddChar G ℂ))) (t := (Finset.univ : Finset G))]
  simp_rw [← Finset.mul_sum, AddChar.sum_apply_eq_ite,sub_eq_zero,mul_ite,mul_zero]
  simp only [Finset.sum_ite_eq,Finset.mem_univ,ite_true,← Finset.sum_mul]
  push_cast
  simp only [pow_two];ring
private theorem ftMove {ι : Type*} (S : Finset ι) (w : ι → ℝ) (a : ι → G) (f : G → ℝ) (χ : AddChar G ℂ) :
  FT (fun z => ∑ i ∈ S, w i*f (a i+z)) χ = (∑ i ∈ S, (w i:ℂ)*χ (-a i))*FT f χ := by
  classical
  unfold FT
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,Finset.sum_mul]
  rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro i _
  rw [Finset.mul_sum]; apply Fintype.sum_equiv (Equiv.addLeft (a i)); intro x
  change (w i:ℂ)*(f (a i+x):ℂ)*χ x = ((w i:ℂ)*χ (-a i)) * ((f (a i+x):ℂ) * χ (a i+x))
  rw [χ.map_add_eq_mul]; have h : χ (-a i)*χ (a i)=1 := by rw [← χ.map_add_eq_mul];simp
  linear_combination -(w i:ℂ)*(f (a i+x):ℂ)*χ x*h
private theorem contract {ι : Type*} (S : Finset ι) (w : ι → ℝ) (a : ι → G) (lam : ℝ) (f : G → ℝ) (hf : ∑ x, f x=0) (hs : ∀ χ : AddChar G ℂ, χ ≠ 0 → ‖∑ i ∈ S, (w i:ℂ)*χ (a i)‖ ≤ lam) :
    ∑ z, (∑ i ∈ S, w i*f (a i+z))^2 ≤ lam^2 * ∑ z, (f z)^2 := by
  classical
  apply (mul_le_mul_iff_right₀ (show (0:ℝ)<Fintype.card G by positivity)).mp
  rw [← ftEnergy]; rw [mul_left_comm,← ftEnergy,Finset.mul_sum]
  apply Finset.sum_le_sum;intro χ _
  rw [ftMove,norm_mul,mul_pow]
  by_cases hχ : χ=0
  · subst χ; have ez : FT f 0 = 0 := by simp [FT,← Complex.ofReal_sum,hf]
    simp [ez]
  · have h := hs (-χ) (neg_ne_zero.mpr hχ)
    simp only [AddChar.neg_apply] at h
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) h 2) (sq_nonneg _)
/-- The probability-free finite sampler bound. Use `G := Additive (ZMod M)ˣ` for the multiplicative cofactor action. -/
theorem samplerFourier {ι : Type*} (S : Finset ι) (w : ι → ℝ) (a : ι → G) (lam : ℝ) (B T : Finset G) (hB : B.Nonempty) (hw : ∑ i ∈ S, w i = 1) (hs : ∀ χ : AddChar G ℂ, χ ≠ 0 → ‖∑ i ∈ S, (w i:ℂ)*χ (a i)‖ ≤ lam) (hmiss : ∀ z ∈ T, ∀ i ∈ S, a i+z ∉ B) :
  (T.card:ℝ)*((B.card:ℝ)/Fintype.card G) ≤ (Fintype.card G:ℝ)*lam^2*(1-(B.card:ℝ)/Fintype.card G) := by
  classical
  let n : ℝ := Fintype.card G
  let e : ℝ := B.card/n
  let b (z : G) : ℝ := if z ∈ B then 1 else 0
  let g (z : G) := ∑ i ∈ S, w i*b (a i+z)
  have hn : 0<n := by dsimp [n];positivity
  have he : 0<e := div_pos (by exact_mod_cast hB.card_pos) hn
  have hcard : e*n = B.card := div_mul_cancel₀ _ hn.ne'
  have hb : ∑ z, b z = B.card := by simp [b,Finset.sum_ite_mem]
  have hf : ∑ z, (b z-e) = 0 := by rw [Finset.sum_sub_distrib,hb];simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul];change _-n*e=0;linarith
  have he2 : ∑ z, (b z-e)^2 = n*e*(1-e) := by
    have hl (z : G) : (b z-e)^2 = (1-2*e)*b z+e^2 := by dsimp [b];split <;> ring
    simp only [hl,Finset.sum_add_distrib,← Finset.mul_sum,hb,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    change (1-2*e)*B.card + n*e^2 = _;rw [← hcard];ring
  have hmove (z : G) : (∑ i ∈ S, w i*(b (a i+z)-e)) = g z-e := by simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,hw,one_mul,g]
  have hv := contract S w a lam (fun z => b z-e) hf hs
  simp only [hmove,he2] at hv
  have hg := missedMass g e lam he (hv.trans_eq (by dsimp only [n];ring))
  have sub : T ⊆ Finset.univ.filter (fun z => g z=0) := by
    intro z hz; apply Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    exact Finset.sum_eq_zero fun i hi => by simp [b,hmiss z hz i hi]
  exact (mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card sub) he.le).trans hg
end
end V7
