import Lemmas.PencilTransport
namespace E6InstantonComplex
noncomputable section
private def pairReal (v : ACoord) : V →ₗ[ℝ] ℂ where
  toFun x := ∑ i : Fin 27, (v i : ℂ) * ((x ⟨i.val,by omega⟩ : ℂ) - Complex.I * (x ⟨27+i.val,by omega⟩ : ℂ)) / (if i.val<3 then (Real.sqrt 2 : ℂ) else 1)
  map_add' x y := by rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro i _; push_cast; simp only [PiLp.add_apply,Complex.ofReal_add]; ring
  map_smul' c x := by change _ = (c:ℂ) * _; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; push_cast; simp only [PiLp.smul_apply, smul_eq_mul,Complex.ofReal_mul]; ring
/-- The transpose pairing with a real column, evaluated on independent complexified covectors. -/
def chartPair (v : ACoord) : PencilC V →ₗ[ℂ] ℂ := LinearMap.liftBaseChange ℂ (pairReal v)
lemma chartPair_real (k : Fin 27) (x : V) : chartPair (chartColumn k) (pencilReal x) = chartValue k x := by
  change LinearMap.liftBaseChange ℂ _ (TensorProduct.tmul ℝ (1:ℂ) x) = _
  simp [pairReal,chartValue]
private theorem pair_at_zero : chartPair (Pi.single 0 1) = pencilTop := by rfl
/-- ChartFrame uses r_j=96R_j, not the normalized chart generator R_j. -/
def HasElementaryPencilAction (j : Fin 27) : Prop := ∃ a : PencilAction, ∀ (v : ACoord) (z : PencilC V), chartPair (chartR j v) z = 96 * chartPair v (a.oneForm z)
/-- Assemble the 27 chart words in the contravariant order, including their exact normalization. -/
theorem pencilAtlasFromGenerators (elementary : ∀ j : Fin 27, 11 ≤ j.val → HasElementaryPencilAction j) (k : Fin 27) : ∃ (a : PencilAction) (c : ℂ), c ≠ 0 ∧ ∀ x : V, chartValue k x = c * pencilTop (a.oneForm (pencilReal x)) := by
  let ok (v : ACoord) := ∃ (a : PencilAction) (c : ℂ), c ≠ 0 ∧ ∀ z : PencilC V, chartPair v z = c * pencilTop (a.oneForm z)
  have unit : ok (Pi.single 0 1) := ⟨PencilAction.trivial,1,one_ne_zero,fun z => by simp [pair_at_zero,PencilAction.trivial]⟩
  have step (j : Fin 27) (hj : 11 ≤ j.val) (v : ACoord) (hv : ok v) : ok (chartR j v) := by
    obtain ⟨b,hb⟩ := elementary j hj
    obtain ⟨a,c,hc,h⟩ := hv
    exact ⟨b.thenDo a,96*c,mul_ne_zero (by norm_num) hc,fun z => by rw [hb,h,mul_assoc]; rfl⟩
  have word : ok (chartColumn k) := by
    unfold chartColumn
    split_ifs with h0 h16 h17 h25
    · exact unit
    · have hk : k.val ≠ 0 := fun h => h0 (Fin.ext h)
      exact step _ (by change 11 ≤ k.val+10; omega) _ unit
    · exact step 11 (by decide) _ (step 11 (by decide) _ unit)
    · exact step 11 (by decide) _ (step _ (by change 11 ≤ k.val+1; omega) _ unit)
    · exact step 19 (by decide) _ (step 19 (by decide) _ unit)
  obtain ⟨a,c,hc,h⟩ := word
  exact ⟨a,c,hc,fun x => (chartPair_real k x).symm.trans (h (pencilReal x))⟩
end
end E6InstantonComplex
