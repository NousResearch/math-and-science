import Lemmas.DerivMinor
namespace E6InstantonComplex
noncomputable section
abbrev DReal := Fin 27 → ℝ
def rawDMap : DReal →ₗ[ℝ] AC where
  toFun x := (x 0,x 1,x 2,fun i => x ⟨3+i.val,by omega⟩,fun i => x ⟨11+i.val,by omega⟩,fun i => x ⟨19+i.val,by omega⟩)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
def rawDUnit (i : Fin 27) : AC := rawDMap (Pi.single i 1)
def dScale (i : Fin 27) : ℝ := if i.val<3 then Real.sqrt 2 else 1
lemma dScale_ne (i : Fin 27) : dScale i ≠ 0 := by unfold dScale; split <;> positivity
lemma basisA_scaled (i : Fin 27) : unpackA (basisA i) = dScale i • rawDUnit i := by
  ext <;> simp only [unpackA,basisA,toAlbert27,rawDUnit,rawDMap,LinearMap.coe_mk,AddHom.coe_mk,Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,smul_eq_mul,Pi.single_apply,dScale,Fin.ext_iff]
  all_goals split_ifs <;> simp_all <;> omega

def dOper (A B : Albert) : Module.End ℝ AC := (prodL A).comp (prodL B) - (prodL B).comp (prodL A)
lemma dOper_apply (A B : Albert) (u : AC) : dOper A B u = unpackA (jderiv A B (packA u)) := by
  simp only [dOper,LinearMap.sub_apply,LinearMap.comp_apply,mulRep,pack_unpack]; rfl
lemma prodL_scaled (r : ℝ) (u : AC) : prodL (packA (r • u)) = r • prodL (packA u) := by
  apply LinearMap.ext; intro v
  rw [mulRep]; change unpackA (jmul (packA (r • u)) (packA v)) = r • prodL (packA u) v
  rw [jprod_smul,mulRep]
def dPairScale (p : DPair) := dScale p.1 * dScale p.2
lemma dPairScale_ne (p : DPair) : dPairScale p ≠ 0 := mul_ne_zero (dScale_ne _) (dScale_ne _)
def rawDOper (p : DPair) := dOper (packA (rawDUnit p.1)) (packA (rawDUnit p.2))
lemma dOper_basis (p : DPair) : dOper (basisA p.1) (basisA p.2) = dPairScale p • rawDOper p := by
  have h (i : Fin 27) : basisA i = packA (dScale i • rawDUnit i) := congrArg packA (basisA_scaled i)
  simp only [h, dOper, prodL_scaled, rawDOper, dPairScale,LinearMap.smul_comp,LinearMap.comp_smul,smul_sub,smul_smul]
  rw [mul_comm (dScale p.2) (dScale p.1)]
def dFormEntry (T : Module.End ℝ AC) (t : IncTuple 2) := innerL (reAlbert (eVec (t.1 1))) (T (unpackA (reAlbert (eVec (t.1 0))))) + innerL (imAlbert (eVec (t.1 1))) (T (unpackA (imAlbert (eVec (t.1 0)))))
def dOperForm : (Module.End ℝ AC) →ₗ[ℝ] Form 2 where
  toFun T := (EuclideanSpace.equiv (IncTuple 2) ℝ).symm (dFormEntry T)
  map_add' T U := by ext t; change dFormEntry (T+U) t = dFormEntry T t + dFormEntry U t; simp only [dFormEntry,LinearMap.add_apply,map_add]; abel
  map_smul' r T := by ext t; change dFormEntry (r • T) t = r * dFormEntry T t; simp only [dFormEntry,LinearMap.smul_apply,map_smul,smul_eq_mul,mul_add]
theorem derivGen_from_oper (p : DPair) : derivGen p = dPairScale p • dOperForm (rawDOper p) := by
  rw [←map_smul,←dOper_basis]; ext t
  change _ = innerL _ (dOper _ _ _) + innerL _ (dOper _ _ _)
  simp only [dOper_apply]; rfl
end
end E6InstantonComplex
