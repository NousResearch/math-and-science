import Lemmas.PullForms
namespace E8So16InstantonComplex
noncomputable section
def uIx (i : Fin 128) (s : Bool) : Fin 128 := ⟨i.val%64 + (if s then 64 else 0),by split <;> omega⟩
private lemma ixIx : ∀ (i : Fin 128) (s t : Bool), uIx (uIx i s) t = uIx i t := by decide +kernel
private lemma ixSelf : ∀ i : Fin 128, uIx i (decide (64 ≤ i.val)) = i := by decide +kernel
private lemma ixLow : ∀ i : Fin 128, (uIx i false).val < 64 := by decide +kernel
private lemma ixHigh : ∀ i : Fin 128, ¬ (uIx i true).val < 64 := by decide +kernel
private lemma ixCanon : ∀ i : Fin 128, canonical (uIx i true) = canonical i := by decide +kernel
lemma uIx_mask : ∀ i s, splitMask (uIx i s) = colMask i s := by decide +kernel
private lemma signNe (i : Fin 128) : (bSgn (canonical i) : ℂ) ≠ 0 := by
  have h : ∀ j : Fin 128, bSgn (canonical j) ≠ 0 := by decide +kernel
  exact_mod_cast h i

def uMap : CV →ₗ[ℂ] CV where
  toFun x i := if i.val < 64 then x (uIx i false) + Complex.I * x (uIx i true) else (bSgn (canonical i) : ℂ) * (x (uIx i false) - Complex.I * x (uIx i true))
  map_add' x y := by funext i; by_cases h : i.val < 64 <;> simp [h] <;> ring
  map_smul' c x := by funext i; by_cases h : i.val < 64 <;> simp [h] <;> ring
private lemma uInj : Function.Injective uMap := by
  apply LinearMap.ker_eq_bot.mp; apply LinearMap.ker_eq_bot'.mpr
  intro x hx; funext i
  have h1 := congrFun hx (uIx i false); have h2 := congrFun hx (uIx i true)
  simp only [uMap,LinearMap.coe_mk,AddHom.coe_mk,ixLow,ite_true,ixIx,Pi.zero_apply] at h1
  simp only [uMap,LinearMap.coe_mk,AddHom.coe_mk,ixHigh,ite_false,ixIx,ixCanon,Pi.zero_apply,mul_eq_zero,signNe,false_or,sub_eq_zero] at h2
  have e : Complex.I * x (uIx i true) = 0 := by linear_combination (h1 - h2) / 2
  have ez := (mul_eq_zero.mp e).resolve_left Complex.I_ne_zero
  rw [← ixSelf i]; cases decide (64 ≤ i.val) <;> simp_all
noncomputable def compactChange : CV ≃ₗ[ℂ] CV := uMap.linearEquivOfInjective uInj rfl
private lemma toIx : ∀ i j : Fin 128, ∀ s : Bool, (i = uIx j s) ↔ i.val%64 = j.val%64 ∧ decide (64 ≤ i.val) = s := by decide +kernel
private lemma ofIx : ∀ i j : Fin 128, ∀ s : Bool, (uIx j s = i) ↔ j.val%64 = i.val%64 ∧ decide (64 ≤ i.val) = s := by decide +kernel
lemma compactChange_basis (i : Fin 128) : compactChange (csBasis i) = ∑ s : Bool, colVal i s • csBasis (uIx i s) := by
  funext j
  simp only [compactChange,LinearMap.linearEquivOfInjective_apply,uMap,LinearMap.coe_mk,AddHom.coe_mk,Fintype.sum_bool,Pi.add_apply,Pi.smul_apply,csBasis,Pi.basisFun_apply,Pi.single_apply,smul_eq_mul,colVal,Bool.false_eq_true,ite_false,ite_true,toIx,ofIx]
  by_cases hm : j.val%64 = i.val%64
  · have hh : canonical j = canonical i := by unfold canonical; congr 2
    by_cases hj : j.val < 64 <;> by_cases hi : i.val < 64 <;> simp [hm,hh,hj,hi,show (64 ≤ j.val) ↔ ¬j.val<64 by omega,show (64 ≤ i.val) ↔ ¬i.val<64 by omega]
  · simp [hm]
end
end E8So16InstantonComplex
