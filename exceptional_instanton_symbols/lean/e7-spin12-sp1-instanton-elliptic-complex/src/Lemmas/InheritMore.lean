import Lemmas.QuarticInherited
namespace E7Spin12Sp1InstantonComplex.InheritMore
/-- A nonzero index can occur next to the axis only if two remaining signs can supply the residual in every component. -/
def candidates (w : Weight) := (List.finRange 64).filter fun i => decide (i ≠ 0) && (List.finRange 7).all fun u => decide (-2 ≤ w u - vecWt 0 u - vecWt i u ∧ w u - vecWt 0 u - vecWt i u ≤ 2)
private lemma bounds (i : Fin 64) (u : Fin 7) : -1 ≤ vecWt i u ∧ vecWt i u ≤ 1 := by unfold vecWt paritySign; split <;> split <;> decide
private lemma mem_c (w : Weight) (i j k : Fin 64) (hi : i ≠ 0) (h : ∀ u, w u = vecWt 0 u + vecWt i u + vecWt j u + vecWt k u) : i ∈ candidates w := by
  simp only [candidates,List.mem_filter,List.mem_finRange,true_and,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
  refine ⟨hi,fun u _ => ?_⟩
  have := bounds j u; have := bounds k u; rw [h u]; omega
/-- Complete pruned axis-hit test, independent of signed support or rank elimination. -/
def hit (w : Weight) : Bool :=
  let L := candidates w
  L.any fun i => L.any fun j => decide (i < j) && L.any fun k => decide (j < k) && (List.finRange 7).all fun u => decide (w u = vecWt 0 u + vecWt i u + vecWt j u + vecWt k u)
private lemma hit_spec (w : Weight) : hit w = true ↔ ∃ (i j k : Fin 64), 0 < i ∧ i < j ∧ j < k ∧ ∀ u, w u = vecWt 0 u + vecWt i u + vecWt j u + vecWt k u := by
  simp only [hit,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_finRange,forall_const]
  constructor
  · rintro ⟨i,hi,j,_,hij,k,_,hjk,h⟩
    have hb := (List.mem_filter.mp hi).2
    simp only [Bool.and_eq_true,decide_eq_true_eq] at hb
    exact ⟨i,j,k,Fin.pos_iff_ne_zero.mpr hb.1,hij,hjk,h⟩
  · rintro ⟨i,j,k,hi,hij,hjk,h⟩
    refine ⟨i,mem_c _ _ _ _ (ne_of_gt hi) h,j,mem_c _ j i k (ne_of_gt (hi.trans hij)) ?_,hij,k,mem_c _ k i j (ne_of_gt ((hi.trans hij).trans hjk)) ?_,hjk,h⟩ <;> intro u <;> rw [h u] <;> abel
private def mkTuple (i j k : Fin 64) (hi : 0 < i) (hij : i < j) (hjk : j < k) : IncTuple 4 := ⟨![0,i,j,k],Fin.strictMono_iff_lt_succ.mpr (by intro a; fin_cases a <;> first | exact hi | exact hij | exact hjk)⟩
theorem hit_iff (w : Weight) : hit w = true ↔ ∃ t : IncTuple 4, (∃ a, t.val a = 0) ∧ quartic_row_wt t = w := by
  rw [hit_spec]; constructor
  · rintro ⟨i,j,k,hi,hij,hjk,h⟩; refine ⟨mkTuple i j k hi hij hjk,⟨0,rfl⟩,?_⟩
    funext u; unfold quartic_row_wt; rw [Fin.sum_univ_four]; exact (h u).symm
  · rintro ⟨t,⟨a,ha⟩,h⟩
    have h0 : t.val 0 = 0 := by apply le_antisymm _ (Fin.zero_le _); exact (t.property.monotone (Fin.zero_le a)).trans_eq ha
    refine ⟨t.val 1,t.val 2,t.val 3,h0 ▸ ?_,t.property (by decide),t.property (by decide),?_⟩
    · exact t.property (show (0 : Fin 4) < 1 by decide)
    · intro u; rw [← h]; unfold quartic_row_wt; rw [Fin.sum_univ_four,h0]
theorem lift (k : List ℤ) (h : hit (repWt true k) = false) : qcRepRank true k = qcRepRank false (qcListKey false (List.ofFn (repWt true k))) := by
  let w := repWt true k
  have hn : ∀ t : IncTuple 4, (∃ a, t.val a = 0) → quartic_row_wt t ≠ w := fun t ht he => Bool.noConfusion (h.symm.trans ((hit_iff w).mpr ⟨t,ht,he⟩))
  change Module.finrank ℂ (qBlock true w) = _
  rw [deletion_disjoint_weight _ hn,qc_key_ofFn]; exact (QuarticWeyl.full_key_rank w).symm
end E7Spin12Sp1InstantonComplex.InheritMore
