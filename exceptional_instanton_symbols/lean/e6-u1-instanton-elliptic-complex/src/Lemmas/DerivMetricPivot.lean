import Lemmas.DerivFormConjugation
namespace E6InstantonComplex
noncomputable section
def dRead (i : Fin 27) (u : AC) : ℝ := if i=0 then u.1 else if i=1 then u.2.1 else if i=2 then u.2.2.1 else if h : i.val<11 then u.2.2.2.1 ⟨i.val-3,by omega⟩ else if h : i.val<19 then u.2.2.2.2.1 ⟨i.val-11, by omega⟩ else u.2.2.2.2.2 ⟨i.val-19,by omega⟩
def dReadL (i : Fin 27) : AC →ₗ[ℝ] ℝ where
  toFun := dRead i
  map_add' _ _ := by unfold dRead; split_ifs <;> rfl
  map_smul' _ _ := by unfold dRead; split_ifs <;> rfl
lemma dRead_ext {x y : AC} (h : ∀ i, dReadL i x = dReadL i y) : x = y := by
  have inv (v : AC) : rawDMap (fun i => dReadL i v) = v := by
    rcases v with ⟨a,b,c,x,y,z⟩; dsimp [rawDMap]; congr 1 <;> try rfl
    repeat' apply Prod.ext
    all_goals first | rfl | (funext k; fin_cases k <;> rfl)
  exact (inv x).symm.trans ((congrArg rawDMap (funext h)).trans (inv y))
lemma dRead_toAlbert (u : DReal) (i : Fin 27) : dReadL i (unpackA (toAlbert27 u)) = dScale i * u i := by
  fin_cases i <;> simp [dReadL,dRead,dScale,unpackA,toAlbert27]
lemma inner_raw_off (i : Fin 27) (hi : 3 ≤ i.val) (v : AC) : innerL (packA (rawDUnit i)) v = dReadL i v := by
  have hsc : dScale i = 1 := if_neg (by omega)
  have he : packA (rawDUnit i) = basisA i := by have h := basisA_scaled i; rw [hsc, one_smul] at h; exact (congrArg packA h).symm
  obtain ⟨u,hu⟩ := coord27_surj (packA v)
  rw [←show unpackA (packA v) = v from rfl,←hu,dRead_toAlbert,hsc,one_mul,he]
  change jinner (toAlbert27 u) (toAlbert27 (Pi.single i 1)) = u i
  simp [albertMetric,Pi.single_apply,mul_ite]
lemma picked_high : ∀ i : Fin 52, 3 ≤ (derivPick i).2.val := by decide +kernel
lemma innerL_basis_scaled (i : Fin 27) (u : AC) : innerL (basisA i) u = dScale i * innerL (packA (rawDUnit i)) u := by
  change jinner (packA u) (basisA i) = dScale i * jinner (packA u) _
  rw [jinner_comm (packA u),jinner_comm (packA u)]
  change innerL (packA u) (unpackA (basisA i)) = _
  rw [basisA_scaled,map_smul]; rfl
lemma dOperForm_pivot (i : Fin 52) (T : Module.End ℝ AC) : derivPivot i (dOperForm T) = dPairScale (derivPick i) * dReadL (derivPick i).2 (T (rawDUnit (derivPick i).1)) := by
  let p := derivPick i
  change innerL (reAlbert (eVec (realIdx p.2))) (T (unpackA (reAlbert (eVec (realIdx p.1))))) + innerL (imAlbert (eVec (realIdx p.2))) (T (unpackA (imAlbert (eVec (realIdx p.1))))) = _
  rw [re_realIdx,re_realIdx,im_zero _ (show p.2.val < 27 from p.2.isLt)]
  change innerL (basisA p.2) (T (unpackA (basisA p.1))) + jinner _ albertZero = _
  rw [jinner_zero_right,add_zero,basisA_scaled,map_smul,map_smul,innerL_basis_scaled,inner_raw_off p.2 (picked_high i)]
  change dScale p.1 * (dScale p.2 * _) = (dScale p.1 * dScale p.2) * _
  ring
end
end E6InstantonComplex
