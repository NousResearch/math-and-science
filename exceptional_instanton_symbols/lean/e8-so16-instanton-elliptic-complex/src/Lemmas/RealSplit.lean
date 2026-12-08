import Lemmas.CompactForms
import Lemmas.CompactChange
import Lemmas.QuadraticContainment
namespace E8So16InstantonComplex
private lemma expandPair (f : CAlt 2) (c : Fin 2 → Bool → ℂ) (v : Fin 2 → Bool → CV) : f (fun k => ∑ s : Bool, c k s • v k s) = ∑ i : Bool, ∑ j : Bool, c 0 i * f ![v 0 i,v 1 j] * c 1 j := by
  change f.toMultilinearMap (fun k => ∑ s : Bool, c k s • v k s) = _
  rw [MultilinearMap.map_sum]
  simp_rw [MultilinearMap.map_smul_univ]
  rw [← (finTwoArrowEquiv Bool).symm.sum_comp, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _
  simp only [Fin.prod_univ_two,smul_eq_mul]
  have he : (fun k => v k ((finTwoArrowEquiv Bool).symm (i,j) k)) = ![v 0 i,v 1 j] := by funext l; fin_cases l <;> rfl
  rw [he]; change (c 0 i * c 1 j) * f ![v 0 i,v 1 j] = _; ring
lemma compact_pull (h : CompactCongruence) (g : Fin 120) (t : IncTuple 2) : pullForms compactChange 2 (compactForm g) t = 2 * (so16Entry g (t.1 0) (t.1 1) : ℂ) := by
  let f := (altCoords 2).symm (compactForm g)
  change altCoords 2 (f.compLinearMap compactChange.toLinearMap) t = _
  rw [altCoords_eval,AlternatingMap.compLinearMap_apply]
  change f (fun k => compactChange (csBasis (t.1 k))) = _
  simp_rw [compactChange_basis]; rw [expandPair,← h g (t.1 0) (t.1 1)]
  apply Finset.sum_congr rfl; intro a _; apply Finset.sum_congr rfl; intro b _
  have he : ![csBasis (uIx (t.1 0) a), csBasis (uIx (t.1 1) b)] = csBasis ∘ ![uIx (t.1 0) a,uIx (t.1 1) b] := by funext l; fin_cases l <;> rfl
  rw [he,show f _ = _ from compactForm_eval g _ _,uIx_mask,uIx_mask]
theorem real_split (h : CompactCongruence) : SplitBridge := by
  apply real_split_of_generator_mem compactChange; intro g
  refine ⟨(2:ℂ)⁻¹ • compactForm g, Submodule.smul_mem _ _ (compactForm_mem g), ?_⟩
  change pullForms compactChange 2 ((2:ℂ)⁻¹ • compactForm g) = _
  rw [map_smul]; funext t; simp [Pi.smul_apply,compact_pull h]
end E8So16InstantonComplex
