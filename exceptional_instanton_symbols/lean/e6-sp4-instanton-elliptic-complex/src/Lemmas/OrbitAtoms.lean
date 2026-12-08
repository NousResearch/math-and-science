import Lemmas.OrbitSparse
namespace E6Sp4InstantonComplex
open ThreeRow
noncomputable def orbitAtom (q : Fin 42 × Fin 42) : TrAltCF 2 := Matrix.detRowAlternating.compLinearMap ((LinearMap.pi fun i : Fin 2 => LinearMap.proj (R:=ℂ) (φ:=fun _ : Fin 42 => ℂ) (![q.1,q.2] i)) : CV →ₗ[ℂ] Fin 2 → ℂ)
theorem orbitAtom_apply (q : Fin 42 × Fin 42) (v : Fin 2 → CV) : orbitAtom q v = v 0 q.1 * v 1 q.2 - v 0 q.2 * v 1 q.1 := by rw [orbitAtom,AlternatingMap.compLinearMap_apply]; exact Matrix.det_fin_two _
noncomputable def orbitAltList (l : List OP) : TrAltCF 2 := (l.map fun p => (p.2:ℂ) • orbitAtom p.1).sum
private theorem basis_atom (q : OP) (hq : q.1.1 < q.1.2) (t : IncTuple 2) : (q.2:ℂ)*orbitAtom q.1 (trCB ∘ t.val) = if q.1 = (t.val 0,t.val 1) then (q.2:ℂ) else 0 := by
  have ht := t.property (by decide : (0:Fin 2) < 1)
  simp only [orbitAtom_apply,Function.comp_apply,Pi.basisFun_apply,Pi.single_apply,Prod.mk.injEq]
  split_ifs <;> simp_all <;> grind
private theorem alt_basis (l : List OP) (hl : ∀ q ∈ l, q.1.1 < q.1.2) (t : IncTuple 2) : orbitAltList l (trCB ∘ t.val) = (orbitCoeff l (t.val 0,t.val 1) : ℂ) := by
  induction l with
  | nil => simp [orbitAltList,orbitCoeff]
  | cons p l ih =>
    simp only [orbitAltList,List.map_cons,List.sum_cons,AlternatingMap.add_apply,AlternatingMap.smul_apply,smul_eq_mul,orbitCoeff,Int.cast_add] at *
    rw [ih (fun q hq => hl q (by simp [hq])),basis_atom p (hl p (by simp))]
    simp [apply_ite]
private theorem coeff_atom (l : List (IncTuple 2 × ℤ)) (t : IncTuple 2) : orbitCoeff (l.map atom) (t.val 0,t.val 1) = val l t := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    have he : (p.1.val 0,p.1.val 1) = (t.val 0,t.val 1) ↔ p.1=t := by constructor; intro h; apply Subtype.ext; funext j; fin_cases j; exact (Prod.mk.inj h).1; exact (Prod.mk.inj h).2; rintro h; rw [h]
    simp only [List.map_cons,orbitCoeff,val,List.sum_cons,atom,he] at *; rw [ih]
theorem orbit_split_alt (g : Fin 36) : trAlt 2 (splitForm g) = orbitAltList (pairs g) := by
  apply (trAlt 2).symm.injective
  funext t
  rw [LinearEquiv.symm_apply_apply,trAlt_inv,alt_basis, pairs_eq,coeff_atom,row2_spec]; rfl
  intro q hq
  rw [pairs_eq] at hq; obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hq
  exact p.1.property (by decide : (0:Fin 2)<1)
end E6Sp4InstantonComplex
