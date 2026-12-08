import Lemmas.OrbitAtoms
namespace E6Sp4InstantonComplex
theorem orbitCoeff_append {α : Type} [DecidableEq α] (l r : List (α × ℤ)) (a : α) : orbitCoeff (l++r) a = orbitCoeff l a + orbitCoeff r a := by simp [orbitCoeff]
theorem orbitCoeff_flat {α β : Type} [DecidableEq α] (l : List β) (f : β → List (α × ℤ)) (a : α) : orbitCoeff (l.flatMap f) a = (l.map fun b => orbitCoeff (f b) a).sum := by induction l with | nil => rfl | cons p l ih => simp only [List.flatMap_cons,orbitCoeff_append,ih,List.map_cons,List.sum_cons]
private def innerL (a : Fin 42 × ℤ) (c : ℤ) (l : OrbitList) : List OP := l.filterMap fun b => if a.1=b.1 then none else if a.1<b.1 then some ((a.1,b.1),c*a.2*b.2) else some ((b.1,a.1),-(c*a.2*b.2))
private theorem coeff_cons {α : Type} [DecidableEq α] (p : α × ℤ) (l : List (α × ℤ)) (i : α) : orbitCoeff (p::l) i = (if p.1=i then p.2 else 0) + orbitCoeff l i := rfl
private theorem inner_spec (a : Fin 42 × ℤ) (c : ℤ) (l : OrbitList) (i j : Fin 42) (hij : i<j) : orbitCoeff (innerL a c l) (i,j) = c*a.2*((if a.1=i then orbitCoeff l j else 0) - (if a.1=j then orbitCoeff l i else 0)) := by
  induction l with
  | nil => simp [innerL,orbitCoeff]
  | cons b l ih =>
    by_cases he : a.1=b.1
    · have hL : innerL a c (b::l) = innerL a c l := by simp [innerL,he]
      rw [hL,ih,coeff_cons,coeff_cons]; split_ifs <;> simp_all <;> first | omega | ring
    · by_cases hf : a.1<b.1
      · have hL : innerL a c (b::l) = ((a.1,b.1),c*a.2*b.2)::innerL a c l := by simp [innerL,he,hf]
        rw [hL,coeff_cons,ih,coeff_cons,coeff_cons]; simp only [Prod.mk.injEq]; split_ifs <;> simp_all [mul_add,mul_neg] <;> first | omega | ring
      · have hL : innerL a c (b::l) = ((b.1,a.1),-(c*a.2*b.2))::innerL a c l := by simp [innerL,he,hf]
        rw [hL,coeff_cons,ih,coeff_cons,coeff_cons]; simp only [Prod.mk.injEq]; split_ifs <;> simp_all [mul_add,mul_neg,add_comm] <;> first | omega | ring
theorem orbitTrans_spec (q : OP) (f : Fin 42 → OrbitList) (i j : Fin 42) (hij : i<j) : orbitCoeff (ortTrans f q) (i,j) = q.2*(orbitCoeff (f q.1.1) i * orbitCoeff (f q.1.2) j - orbitCoeff (f q.1.1) j * orbitCoeff (f q.1.2) i) := by
  change orbitCoeff ((f q.1.1).flatMap (fun a => innerL a q.2 (f q.1.2))) _ = _
  rw [orbitCoeff_flat]
  simp_rw [inner_spec _ _ _ i j hij]
  generalize f q.1.1 = l
  induction l with
  | nil => simp [orbitCoeff]
  | cons a l ih => simp only [List.map_cons,List.sum_cons,orbitCoeff] at *; rw [ih]; split_ifs <;> ring
end E6Sp4InstantonComplex
