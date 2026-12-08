import Lemmas.OrbitFrames
namespace E6Sp4InstantonComplex
private abbrev OL := List (Fin 42 × ℤ)
private def invCols : List OL := [
[(0,1)],[(8,1)],[(4,1)],[(12,1)],[(2,1)],[(10,1)],[(6,1)],[(14,1)],[(1,1)],[(9,1)],[(5,1)],[(13,1)],[(3,1)],[(11,1)],[(7,1)],[(15,1)],
[(0,-1),(12,1),(36,1)],[(2,-1),(14,1),(38,1)],[(1,-1),(13,1),(37,1)],[(3,-1),(15,1),(39,1)],[(0,1),(10,-1),(32,-1)],[(4,1),(14,-1),(34,-1)],[(1,1),(11,-1),(33,-1)],[(5,1),(15,-1),(35,-1)],[(0,-1),(6,1),(28,1)],[(8,-1),(14,1),(30,1)],[(1,-1),(7,1),(29,1)],[(9,-1),(15,1),(31,1)],[(0,-1),(9,1),(24,1)],[(4,-1),(13,1),(26,1)],[(2,-1),(11,1),(25,1)],[(6,-1),(15,1),(27,1)],[(0,1),(5,-1),(20,-1)],[(8,1),(13,-1),(22,-1)],[(2,1),(7,-1),(21,-1)],[(10,1),(15,-1),(23,-1)],[(0,-1),(3,1),(16,1)],[(8,-1),(11,1),(18,1)],[(4,-1),(7,1),(17,1)],[(12,-1),(15,1),(19,1)],[(0,-2),(3,1),(5,1),(10,1),(12,1),(15,-2),(16,1),(19,-1),(20,1),(23,-1),(32,1),(35,-1),(36,1),(39,-1),(40,-1),(41,-1)],[(3,-1),(5,1),(10,1),(12,-1),(16,-1),(19,1),(20,1),(23,-1),(32,1),(35,-1),(36,-1),(39,1),(40,1),(41,-1)]]
private def comb (f : Fin 42 → OL) (l : OL) : OL := l.flatMap fun p => (f p.1).map fun q => (q.1,p.2*q.2)
noncomputable def orbitEval (z : CV) (l : List (Fin 42 × ℤ)) : ℂ := (l.map fun p => (p.2:ℂ)*z p.1).sum
private theorem eval_comb (f : Fin 42 → OL) (z : CV) (l : OL) : orbitEval z (comb f l) = orbitEval (fun i => orbitEval z (f i)) l := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    simp only [comb,List.flatMap_cons,orbitEval,List.map_append,List.sum_append,List.map_map,List.map_cons,List.sum_cons, Function.comp_def,Int.cast_mul,mul_assoc] at *
    rw [ih,List.sum_map_mul_left]
private theorem eval_coeff (z : CV) (l : OL) : orbitEval z l = ∑ i, (orbitCoeff l i : ℂ) * z i := by
  induction l with
  | nil => simp [orbitEval,orbitCoeff]
  | cons p l ih =>
    simp only [orbitEval,List.map_cons,List.sum_cons,orbitCoeff,Int.cast_add,add_mul,Finset.sum_add_distrib] at *
    rw [ih]
    congr 1
    simp [apply_ite,ite_mul]
set_option maxHeartbeats 6000000 in
private theorem inv_cert (i : Fin 42) : ∀ j : Fin 42, orbitCoeff (comb orbitColumn (invCols.getD i.val [])) j = if j=i then 2 else 0 := by fin_cases i <;> decide +kernel
theorem orbit_translate_detect (z : CV) (hz : z ≠ 0) : ∃ m : Fin 42, orbitEval z (orbitColumn m) ≠ 0 := by
  by_contra! h
  apply hz
  funext i
  have he := eval_comb orbitColumn z (invCols.getD i.val [])
  rw [eval_coeff,Finset.sum_congr rfl (fun j _ => congrArg (fun a : ℤ => (a:ℂ)*z j) (inv_cert i j))] at he
  have hh : (fun j => orbitEval z (orbitColumn j)) = (0 : CV) := funext h
  rw [hh] at he
  simp [orbitEval,apply_ite,ite_mul] at he
  exact he
end E6Sp4InstantonComplex
