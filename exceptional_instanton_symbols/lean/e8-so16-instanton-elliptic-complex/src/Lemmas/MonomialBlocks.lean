import Lemmas.QuarticBlocks
import Lemmas.AxisSymmetry
import Mathlib.Data.Fin.Tuple.Sort
namespace E8So16InstantonComplex
noncomputable section
def reord {k} (p : Equiv.Perm (Fin 128)) (t : IncTuple k) : IncTuple k := let v := p ∘ t.val; ⟨v ∘ Tuple.sort v, (Tuple.monotone_sort v).strictMono_of_injective ((p.injective.comp t.2.injective).comp (Tuple.sort v).injective)⟩
private lemma monoValue {k} (e : CV ≃ₗ[ℂ] CV) (p : Equiv.Perm (Fin 128)) (s : Fin 128 → ℂ) (hb : ∀ i, e (csBasis i) = s i • csBasis (p i)) (t : IncTuple k) : ∃ c : ℂ, ∀ u : CF k, pullForms e k u t = c * u (reord p t) := by
  let v := p ∘ t.val; let σ := Tuple.sort v
  have co (u : CF k) : ((altCoords k).symm u) (csBasis ∘ v) = ((Equiv.Perm.sign σ.symm : ℤˣ) : ℤ) • u (reord p t) := by
    let f := (altCoords k).symm u
    have he := f.map_perm (csBasis ∘ (reord p t).val) σ.symm
    have ht : (csBasis ∘ (reord p t).val) ∘ σ.symm = csBasis ∘ v := by funext l; change csBasis (v (σ (σ.symm l))) = csBasis (v l); rw [σ.apply_symm_apply]
    rw [ht,← altCoords_eval k f (reord p t)] at he
    change f (csBasis ∘ v) = ((Equiv.Perm.sign σ.symm : ℤˣ) : ℤ) • (altCoords k f) (reord p t) at he
    simpa only [f,LinearEquiv.apply_symm_apply] using he
  refine ⟨(∏ j, s (t.val j)) * (((Equiv.Perm.sign σ.symm : ℤˣ) : ℤ) : ℂ), fun u => ?_⟩
  let f := (altCoords k).symm u
  change altCoords k (f.compLinearMap e.toLinearMap) t = _
  rw [altCoords_eval,AlternatingMap.compLinearMap_apply]
  change f (fun j => e (csBasis (t.1 j))) = _
  simp_rw [hb]; change f.toMultilinearMap (fun j => s (t.val j) • csBasis (v j)) = _
  rw [MultilinearMap.map_smul_univ]; change (∏ j, s (t.val j)) * f (csBasis ∘ v) = _
  rw [co u, zsmul_eq_mul]; ring
lemma mono_filter {k} (e : CV ≃ₗ[ℂ] CV) (p : Equiv.Perm (Fin 128)) (s : Fin 128 → ℂ) (hb : ∀ i, e (csBasis i) = s i • csBasis (p i)) (P Q : IncTuple k → Prop) (h : ∀ t, P (reord p t) ↔ Q t) : (pullForms e k).toLinearMap.comp (rowFilter P) = (rowFilter Q).comp (pullForms e k).toLinearMap := by
  apply LinearMap.ext; intro u; funext t
  obtain ⟨c,hc⟩ := monoValue e p s hb t
  change pullForms e k (rowFilter P u) t = rowFilter Q (pullForms e k u) t
  rw [hc]; by_cases hq : Q t <;> simp [rowFilter,h t,hq,hc]
lemma monomial_filtered_rank {k} (e : CV ≃ₗ[ℂ] CV) (p : Equiv.Perm (Fin 128)) (s : Fin 128 → ℂ) (hb : ∀ i, e (csBasis i) = s i • csBasis (p i)) (hi : (splitIdeal 2).map (pullForms e 2).toLinearMap = splitIdeal 2) (P Q : IncTuple k → Prop) (h : ∀ t, P (reord p t) ↔ Q t) : Module.finrank ℂ ((splitIdeal k).map (rowFilter P)) = Module.finrank ℂ ((splitIdeal k).map (rowFilter Q)) := by
  rw [← (pullForms e k).finrank_map_eq ((splitIdeal k).map (rowFilter P)),← Submodule.map_comp,mono_filter e p s hb P Q h,Submodule.map_comp,pullForms_ideal e hi k]
end
end E8So16InstantonComplex
