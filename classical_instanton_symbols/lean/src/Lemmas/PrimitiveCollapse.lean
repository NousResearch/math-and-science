import Lemmas.CIICoefficientLefschetz
import Lemmas.CIIHigherWordImage

namespace CartanClassicalInstantonSymbols
open Bicolor

private theorem model_L_inj {q k : ℕ} (h : k < q) :
    Function.Injective (lefschetz (k := k) (E := CiiPos q) ciiU ciiV) := by
  apply (injective_iff_map_eq_zero _).2
  intro a ha
  let f := ciiCoefficientEquiv q (k+2) k a
  have hh : ciiKCL f.val = 0 := by rw [← cii_coeff_l, ha, map_zero]; rfl
  have hpart (v : ℂ →ₗ[ℝ] ℝ) (n : ℤ) : (fun x => v (f.val n x)) = 0 := by
    apply cii_lefschetz_injective h
    · intro x hx
      rw [f.property n x (Or.inr (Or.inr (by exact_mod_cast hx))), map_zero]
    · funext x
      have H := congrArg v (congrFun (congrFun hh n) x)
      simp only [ciiKCL,map_sum,Pi.zero_apply,map_zero] at H
      change (∑ i, ciiRaise i (fun x => v (f.val n x))) x = 0
      rw [← H, Finset.sum_apply]; apply Finset.sum_congr rfl; intro i _; by_cases hi : x i=3 <;> simp [ciiRaise,hi]
  apply (ciiCoefficientEquiv q (k+2) k).injective
  rw [map_zero]; apply Subtype.ext; funext n x
  exact Complex.ext (congrFun (hpart Complex.reLm n) x) (congrFun (hpart Complex.imLm n) x)

private theorem dimKey (q m k : ℕ) : Module.finrank ℂ (CiiKey q m k →₀ ℂ) = (m+1) * (q*2).choose k := by
  classical
  rw [Module.finrank_finsupp_self]
  unfold CiiKey
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_congr (Set.powersetCard.ofFinEmbEquiv (n := k) (I := CiiPos q))]
  congr 1
  have he : Fintype.card (CiiPos q) = q*2 := by change Fintype.card (Fin q × Fin 2) = _; simp
  rw [← he, ← Fintype.card_finset_len]
  exact Fintype.card_congr (Equiv.refl _)

/-- The Lefschetz map across the middle degree is injective between spaces of equal dimension. -/
theorem cii_middle_word_ideal (k : ℕ) : ciiFormalIdeal (k+1) k = ⊤ := by
  let L := lefschetz (k := k) (E := CiiPos (k+1)) ciiU ciiV
  have eqdim : Module.finrank ℂ (Shifted k (CiiPos (k+1))) = Module.finrank ℂ (Model (k+2) (CiiPos (k+1))) := by
    change Module.finrank ℂ (CiiKey (k+1) (k+2) k →₀ ℂ) = Module.finrank ℂ (CiiKey (k+1) (k+2) (k+2) →₀ ℂ)
    rw [dimKey,dimKey,← show (k+1)*2-k = k+2 by omega,Nat.choose_symm (by omega)]
  have onto : Function.Surjective L := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank eqdim).mp (model_L_inj (by omega))
  apply top_unique; intro w _
  have hker : (primitiveMap (E := CiiPos (k+1)) (k := k) ciiU ciiV).ker = ciiFormalIdeal (k+1) k := primitive_kernel (E := CiiPos (k+1)) _ _
  apply hker.le
  apply LinearMap.mem_ker.mpr
  change L.range.mkQ _ = 0
  exact (Submodule.Quotient.mk_eq_zero L.range).mpr (onto _)

private theorem descend {q m : ℕ} (S : Submodule ℝ (Alt (Fin q × Fin 4) m)) (h : ciiEvalIdeal S = (ciiWordEv q m).range) : S = ⊤ := by
  apply top_unique; intro w _
  apply (cii_ev_mem_iff _ _).mp
  rw [h,cii_eval_range]
  exact (cii_ev_mem_iff _ _).mpr trivial

theorem cii_degree_collapse : I3 (K_CII1 2) = ⊤ ∧ I4 (K_CII1 3) = ⊤ := by
  constructor
  · apply descend; rw [(cii_quadratic_products 2).1,← (cii_eval_higher 2).1,cii_middle_word_ideal 1,Submodule.map_top]
  · apply descend; rw [(cii_quadratic_products 3).2,← (cii_eval_higher 3).2,cii_middle_word_ideal 2,Submodule.map_top]
end CartanClassicalInstantonSymbols
