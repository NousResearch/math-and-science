import Lemmas.CIIWordRank
namespace CartanClassicalInstantonSymbols
open Bicolor
variable (q k : ℕ)
noncomputable def ciiEvPair : (Alt (Fin q × Fin 4) k × Alt (Fin q × Fin 4) k) →ₗ[ℝ] ciiEvalIdeal (⊤ : Submodule ℝ (Alt (Fin q × Fin 4) k)) where
  toFun p := ⟨fun v => ⟨p.1 v,p.2 v⟩,(cii_ideal_parts _ _).mpr ⟨_,trivial,_,trivial,by intro v; rfl⟩⟩
  map_add' a b := by rfl
  map_smul' t p := by apply Subtype.ext; funext v; apply Complex.ext <;> simp
lemma cii_ev_pair_bijective : Function.Bijective (ciiEvPair q k) := by
  constructor
  · intro a b h; apply Prod.ext <;> ext v
    · exact congrArg (fun (t : ciiEvalIdeal (⊤ : Submodule ℝ (Alt (Fin q × Fin 4) k))) => ((t : CiiEval q k) v).re) h
    · exact congrArg (fun (t : ciiEvalIdeal (⊤ : Submodule ℝ (Alt (Fin q × Fin 4) k))) => ((t : CiiEval q k) v).im) h
  · rintro ⟨f,h⟩; obtain ⟨a,_,b,_,h⟩ := (cii_ideal_parts _ _).1 h; exact ⟨(a,b),Subtype.ext (funext fun v => (h v).symm)⟩
theorem cii_eval_injective : Function.Injective (ciiWordEv q k) := by
  classical
  let n := Fintype.card (Fin q × Fin 4)
  let b := (Pi.basisFun ℝ (Fin q × Fin 4)).reindex (Fintype.equivFin _)
  let B := (Module.Basis.exteriorPower k b).dualBasis.map (exteriorPower.alternatingMapLinearEquiv (R := ℝ) (M := CiiInput q) (N := ℝ) (n := k)).symm
  let A := Alt (Fin q × Fin 4) k
  let _ : Module.Finite ℝ A := Module.Finite.of_basis B
  have hA : Module.finrank ℝ A = Nat.card (Fin k ↪o Fin n) := (Module.finrank_eq_nat_card_basis B).trans (Nat.card_congr Set.powersetCard.ofFinEmbEquiv).symm
  have : Module.Finite ℂ (ExteriorWords k (CiiBare q)) := Module.Finite.of_surjective ((signs k (CiiBare q)).mkQ) (signs _ _).mkQ_surjective
  have dim := (LinearEquiv.ofBijective _ (cii_ev_pair_bijective q k)).finrank_eq
  rw [Module.finrank_prod] at dim
  have mul := Module.finrank_mul_finrank ℝ ℂ (ciiEvalIdeal (⊤ : Submodule ℝ A)); rw [Complex.finrank_real_complex] at mul
  have bound := cii_word_rank (k := k) (E := CiiBare q) (n := n) (Fintype.equivOfCardEq (by simp [n,CiiBare]; omega))
  have dimE : Module.finrank ℂ (ciiEvalIdeal (⊤ : Submodule ℝ A)) = Module.finrank ℝ A := by change Module.finrank ℝ A + Module.finrank ℝ A = _ at dim; omega
  have rank := (ciiWordEv q k).finrank_range_add_finrank_ker
  rw [cii_eval_range,dimE,hA] at rank
  apply LinearMap.ker_eq_bot.mp; apply Submodule.finrank_eq_zero.mp; omega
noncomputable def ciiEvalEquiv : ExteriorWords k (CiiBare q) ≃ₗ[ℂ] ciiEvalIdeal (⊤ : Submodule ℝ (Alt (Fin q × Fin 4) k)) := (LinearEquiv.ofInjective _ (cii_eval_injective q k)).trans (LinearEquiv.ofEq _ _ (cii_eval_range q k))
end CartanClassicalInstantonSymbols
