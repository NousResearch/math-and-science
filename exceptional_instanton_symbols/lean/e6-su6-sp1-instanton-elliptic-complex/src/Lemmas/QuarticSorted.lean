import Lemmas.QuarticSparse
import Lemmas.Hyperplane
namespace E6Su6Sp1InstantonComplex.QuarticRows
private theorem del_swap {k : ℕ} (t : IncTuple (k+2)) (i : Fin (k+2)) (j : Fin (k+1)) : delT (delT t (i.succAbove j)) (j.predAbove i) = delT (delT t i) j := by
  apply Subtype.ext; funext l; change t.1 ((i.succAbove j).succAbove ((j.predAbove i).succAbove l)) = t.1 (i.succAbove (j.succAbove l)); rw [Fin.succAbove_succAbove_succAbove_predAbove]
private theorem del_sign {n : ℕ} (i : Fin (n+1)) (j : Fin n) : (-1:ℂ)^i.val * (-1)^j.val + (-1)^(i.succAbove j).val * (-1)^(j.predAbove i).val = 0 := by
  by_cases h : j.castSucc < i
  · rw [Fin.succAbove_of_castSucc_lt _ _ h,Fin.predAbove_of_castSucc_lt _ _ h]; simp only [Fin.val_castSucc,Fin.val_pred]; have hp : i.val ≠ 0 := by omega
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hp; rw [hm]; simp [pow_succ]; ring
  · have h' := le_of_not_gt h
    rw [Fin.succAbove_of_le_castSucc _ _ h',Fin.predAbove_of_le_castSucc _ _ h']; simp [pow_succ]; ring
private theorem wedge_apply {k} (x : Fin 40 → ℂ) (a : CF k) (t : IncTuple (k+1)) : cwedge x a t = ∑ i, (-1:ℂ)^i.val * x (t.val i) * a (delT t i) := rfl
private theorem square {k} (x : Fin 40 → ℂ) (a : CF k) : cwedge x (cwedge x a) = 0 := by
  classical
  ext t; change (cwedge x (cwedge x a)) t = 0
  simp only [wedge_apply,Finset.mul_sum]
  let f : Fin (k+2) × Fin (k+1) → ℂ := fun ⟨i,j⟩ => (-1:ℂ)^i.val * x (t.1 i) * ((-1:ℂ)^j.val * x (t.1 (i.succAbove j)) * a (delT (delT t i) j))
  change (∑ i, ∑ j, f (i,j)) = 0
  rw [←Fintype.sum_prod_type]
  apply Finset.sum_involution (fun p _ => (p.1.succAbove p.2,p.2.predAbove p.1))
  case hg₁ => rintro ⟨i,j⟩ _; dsimp only [f]; rw [Fin.succAbove_succAbove_predAbove,del_swap]; linear_combination x (t.1 i) * x (t.1 (i.succAbove j)) * a (delT (delT t i) j) * del_sign i j
  case hg₃ => rintro ⟨i,j⟩ _ _ e; exact Fin.succAbove_ne i j (congrArg Prod.fst e)
  case hg₄ => rintro ⟨i,j⟩ _; simp only [Fin.succAbove_succAbove_predAbove,Fin.predAbove_predAbove_succAbove]
  case g_mem => simp
private theorem addW {k} (x y : Fin 40 → ℂ) : cwedge (k:=k) (x+y) = cwedge x + cwedge y := by
  obtain ⟨L,hL⟩ := split_linear (k:=k); rw [←hL, ←hL, ←hL, map_add]
theorem anticomm {k} (x y : Fin 40 → ℂ) (a : CF k) : cwedge x (cwedge y a) = -cwedge y (cwedge x a) := by
  have h := square (x+y) a
  simp only [addW,LinearMap.add_apply,map_add,square,zero_add,add_zero] at h
  exact eq_neg_of_add_eq_zero_right h
private def qv (a b : Fin 40) (g : Fin 38) : CF 4 := cwedge (Pi.single a (1:ℂ)) (cwedge (Pi.single b (1:ℂ)) (splitForm g))
private theorem to_qv (p : Ix) : castRow (fourRow p) = qv p.1 p.2.1 p.2.2 := by
  unfold qv; rw [zTwo_spec,zWedge_spec,zWedge_spec]; funext t; exact congrArg (fun z : ℤ => (z:ℂ)) (congrFun (fourRow_spec p) t)
private theorem erase_self {k} (i : Fin 40) (a : CF k) : erase i (cwedge (Pi.single i (1:ℂ)) a) = 0 := by
  apply LinearMap.mem_ker.mp; rw [←wedge_range_erase]; exact ⟨a,rfl⟩
abbrev SortedIx := {p : Ix // p.1 < p.2.1}
abbrev SurvivingIx (i : Fin 40) := {p : Ix // p.1 < p.2.1 ∧ p.1 ≠ i ∧ p.2.1 ≠ i}
theorem full_sorted : C4a = Submodule.span ℂ (Set.range (fun p : SortedIx => castRow (fourRow p.val))) := by
  rw [four_sparse]; apply le_antisymm
  · apply Submodule.span_le.mpr; rintro _ ⟨⟨a,b,g⟩,rfl⟩
    change castRow (fourRow (a,b,g)) ∈ _
    rcases lt_trichotomy a b with h|rfl|h
    · exact Submodule.subset_span ⟨⟨(a,b,g),h⟩,rfl⟩
    · have h0 : castRow (fourRow (a,a,g)) = 0 := (to_qv _).trans (square _ _)
      rw [h0]; exact Submodule.zero_mem _
    · have hrev : castRow (fourRow (a,b,g)) = -castRow (fourRow (b,a,g)) := by rw [to_qv,to_qv]; exact anticomm _ _ _
      rw [hrev]; exact Submodule.neg_mem _ (Submodule.subset_span ⟨⟨(b,a,g),h⟩,rfl⟩)
  · apply Submodule.span_le.mpr; rintro _ ⟨p,rfl⟩; exact Submodule.subset_span ⟨p.val,rfl⟩
theorem deleted_sorted (i : Fin 40) : C4a.map (erase i) = Submodule.span ℂ (Set.range (fun p : SurvivingIx i => castRow (eraseRow i (fourRow p.val)))) := by
  rw [full_sorted,Submodule.map_span,←Set.range_comp]; apply le_antisymm
  · apply Submodule.span_le.mpr; rintro _ ⟨⟨⟨a,b,g⟩,hab⟩,rfl⟩
    change erase i (castRow (fourRow (a,b,g))) ∈ _
    by_cases ha : a=i
    · subst a; rw [to_qv]; exact (erase_self _ _).symm ▸ Submodule.zero_mem _
    by_cases hb : b=i
    · subst b; rw [to_qv]; change erase i (cwedge _ (cwedge _ _)) ∈ _; rw [anticomm,map_neg,erase_self,neg_zero]; exact Submodule.zero_mem _
    · rw [cast_eraseRow]; exact Submodule.subset_span ⟨⟨(a,b,g),hab,ha,hb⟩,rfl⟩
  · apply Submodule.span_le.mpr; rintro _ ⟨⟨p,hp⟩,rfl⟩; apply Submodule.subset_span; exact ⟨⟨p,hp.1⟩,cast_eraseRow _ _⟩
end E6Su6Sp1InstantonComplex.QuarticRows
