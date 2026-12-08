import Lemmas.OrbitChecks
import Lemmas.OrbitTranspose
import Lemmas.OrbitTransSpec
namespace E6Sp4InstantonComplex
open ThreeRow
private theorem prCoeff (g : Fin 36) (t : IncTuple 2) : orbitCoeff (pairs g) (t.val 0,t.val 1) = z2 g t := by
  rw [pairs_eq,←row2_spec]
  generalize row2 g = l
  induction l with
  | nil => rfl
  | cons p l ih =>
    have he : (p.1.val 0,p.1.val 1) = (t.val 0,t.val 1) ↔ p.1=t := by constructor; intro h; apply Subtype.ext; funext j; fin_cases j; exact (Prod.mk.inj h).1; exact (Prod.mk.inj h).2; rintro h; rw [h]
    simp only [List.map_cons,orbitCoeff,val,List.sum_cons,atom,he] at *; rw [ih]
private theorem atAtom (m : Fin 42) (t : IncTuple 2) (q : OP) : (4:ℂ)*((q.2:ℂ)*orbitAtom q.1 (fun j => orbitE m (trCB (t.val j)))) = (orbitCoeff (ortTrans (orbitRow m) q) (t.val 0,t.val 1) : ℂ) := by
  rw [orbitTrans_spec _ _ _ _ (t.property (by decide : (0:Fin 2) < 1)),orbitAtom_apply]
  simp only [orbit_row_transpose,orbit_equiv_col,Pi.smul_apply,smul_eq_mul,orbitVec_apply,Int.cast_mul,Int.cast_sub]
  ring
private theorem atList (m : Fin 42) (t : IncTuple 2) (l : List OP) : (4:ℂ)*orbitAltList l (fun j => orbitE m (trCB (t.val j))) = (orbitCoeff (l.flatMap (ortTrans (orbitRow m))) (t.val 0,t.val 1) : ℂ) := by
  induction l with
  | nil => simp [orbitAltList,orbitCoeff]
  | cons p l ih =>
    change 4*( (p.2:ℂ)*orbitAtom p.1 _ + orbitAltList l _) = _
    rw [mul_add,atAtom,ih,List.flatMap_cons,orbitCoeff_append,Int.cast_add]
private theorem scl (l : List OP) (c : ℤ) (p : Fin 42 × Fin 42) : orbitCoeff (l.map (fun q => (q.1,c*q.2))) p = c*orbitCoeff l p := by
  induction l with
  | nil => simp [orbitCoeff]
  | cons q l ih => simp only [orbitCoeff,List.map_cons,List.sum_cons,List.map_map,Function.comp_def] at *; rw [ih,mul_add]; split_ifs <;> simp
private noncomputable def mixCF (l : List (Fin 36 × ℤ)) : CF 2 := (l.map fun q => (q.2:ℂ) • splitForm q.1).sum
private theorem mix_mem (l : List (Fin 36 × ℤ)) : mixCF l ∈ C2a := by
  induction l with
  | nil => exact C2a.zero_mem
  | cons q l ih => exact C2a.add_mem (C2a.smul_mem _ (Submodule.subset_span ⟨q.1,rfl⟩)) ih
private theorem mix_val (l : List (Fin 36 × ℤ)) (t : IncTuple 2) : mixCF l t = (orbitCoeff (l.flatMap (fun p => (pairs p.1).map (fun q => (q.1,p.2*q.2)))) (t.val 0,t.val 1) : ℂ) := by
  induction l with
  | nil => simp [mixCF,orbitCoeff]
  | cons p l ih => change (p.2:ℂ)*splitForm p.1 t + mixCF l t = _; rw [ih,List.flatMap_cons,orbitCoeff_append,scl,prCoeff,Int.cast_add,Int.cast_mul]; rfl
private theorem orb_mem (m : Fin 42) (g : Fin 36) : trPull (orbitE m) 2 (splitForm g) ∈ C2a := by
  apply (C2a.smul_mem_iff (by norm_num : (4:ℂ) ≠ 0)).mp
  have he : (4:ℂ) • trPull (orbitE m) 2 (splitForm g) = mixCF (orbitMix m g) := by
    funext t
    change 4*trPull (orbitE m) 2 (splitForm g) t = _
    rw [trPull_apply,orbit_split_alt,atList,mix_val]; exact congrArg (fun x : ℤ => (x:ℂ)) (orbit_all_checks m g _)
  rw [he]; exact mix_mem _
theorem orbit_expose (z : CV) (hz : z ≠ 0) : ∃ y : CV, y 0 ≠ 0 ∧ RankTriple y = RankTriple z := by
  apply orbit_expose_of_actions _ z hz
  intro m
  refine ⟨orbitE m, ?_, orb_mem m⟩
  rw [orbit_equiv_col,orbit_action_axis,smul_smul]; norm_num
end E6Sp4InstantonComplex
