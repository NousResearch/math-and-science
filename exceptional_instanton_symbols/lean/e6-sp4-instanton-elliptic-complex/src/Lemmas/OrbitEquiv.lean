import Lemmas.OrbitMatrices
namespace E6Sp4InstantonComplex
private def oc (f : Fin 42 → OrbitList) (l : OrbitList) : OrbitList := l.flatMap fun p => (f p.1).map fun q => (q.1,p.2*q.2)
private noncomputable def raw (m : Fin 42) : CV →ₗ[ℂ] CV := trCB.constr ℂ (fun i => orbitVec (orbitMat m false i))
private theorem raw_col (m : Fin 42) (i : Fin 42) : raw m (trCB i) = orbitVec (orbitMat m false i) := Module.Basis.constr_basis _ _ _ _
private theorem raw_comp (m : Fin 42) (l : OrbitList) : raw m (orbitVec l) = orbitVec (oc (orbitMat m false) l) := by
  induction l with
  | nil => simp [orbitVec,oc]
  | cons p l ih =>
    simp only [orbitVec,List.map_cons,List.sum_cons,map_add,map_smul,raw_col,oc,List.flatMap_cons,List.map_append,List.sum_append,List.map_map,Function.comp_def,Int.cast_mul,mul_smul] at *
    rw [ih]; congr 1; simp [List.map_map,Function.comp_def,List.smul_sum]
theorem orbitVec_apply (l : OrbitList) (i : Fin 42) : orbitVec l i = (orbitCoeff l i : ℂ) := by
  induction l with
  | nil => simp [orbitVec,orbitCoeff]
  | cons p l ih =>
    simp only [orbitVec,List.map_cons,List.sum_cons,Pi.add_apply,Pi.smul_apply,smul_eq_mul,orbitCoeff,Int.cast_add] at *
    rw [ih]; simp [Pi.basisFun_apply,Pi.single_apply,eq_comm,apply_ite]
private def idxCert (m i : Fin 42) := oc (orbitMat m false) (orbitMat m true i)
private def ins {α : Type} [LinearOrder α] (p : α × ℤ) : List (α × ℤ) → List (α × ℤ)
  | [] => if p.2=0 then [] else [p]
  | q::r => if p.2=0 then q::r else if p.1=q.1 then (if p.2+q.2=0 then r else (q.1,p.2+q.2)::r) else if p.1<q.1 then p::q::r else q::ins p r
def orbitNorm {α : Type} [LinearOrder α] (l : List (α × ℤ)) := l.foldr ins []
private theorem ins_spec {α : Type} [LinearOrder α] (p : α × ℤ) (l : List (α × ℤ)) (a : α) : orbitCoeff (ins p l) a = (if p.1=a then p.2 else 0)+orbitCoeff l a := by
  induction l with
  | nil => simp [ins,orbitCoeff]; split_ifs <;> simp_all
  | cons q r ih => simp only [ins]; split_ifs <;> simp_all [orbitCoeff] <;> grind
theorem orbitNorm_spec {α : Type} [LinearOrder α] (l : List (α × ℤ)) (a : α) : orbitCoeff (orbitNorm l) a = orbitCoeff l a := by induction l with | nil => rfl | cons p l ih => change orbitCoeff (ins p (orbitNorm l)) a = _; rw [ins_spec,ih]; rfl
set_option maxHeartbeats 6000000 in
private theorem inverse_sparse (m : Fin 42) : ∀ i : Fin 42, orbitNorm (idxCert m i) = [(i,4)] := by fin_cases m <;> decide +kernel
private theorem inverse_all (m i j : Fin 42) : orbitCoeff (idxCert m i) j = if j=i then 4 else 0 := by
  rw [←orbitNorm_spec,inverse_sparse]; simp [orbitCoeff,eq_comm]
private theorem raw_surj (m : Fin 42) : Function.Surjective (raw m) := by
  apply LinearMap.range_eq_top.mp; apply top_unique; rw [←trCB.span_eq]; apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  refine ⟨(1/4:ℂ) • orbitVec (orbitMat m true i),?_⟩
  rw [map_smul,raw_comp]
  funext j
  change (1/4:ℂ) * orbitVec (idxCert m i) j = _
  rw [orbitVec_apply,inverse_all]; by_cases h : j=i <;> simp [h,Pi.basisFun_apply,eq_comm]
noncomputable def orbitE (m : Fin 42) : CV ≃ₗ[ℂ] CV := (LinearEquiv.ofBijective (raw m) ⟨LinearMap.injective_iff_surjective.mpr (raw_surj m),raw_surj m⟩).trans (LinearEquiv.smulOfUnit (M:=CV) (Units.mk0 (1/2:ℂ) (by norm_num)))
theorem orbit_equiv_col (m i : Fin 42) : orbitE m (trCB i) = (1/2:ℂ) • orbitVec (orbitMat m false i) := by change (1/2:ℂ) • raw m (trCB i) = _; rw [raw_col]
end E6Sp4InstantonComplex
