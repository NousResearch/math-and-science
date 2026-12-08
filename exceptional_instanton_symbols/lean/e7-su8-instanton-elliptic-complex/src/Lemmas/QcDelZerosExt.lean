import Lemmas.QcDelOrbitSum
namespace E7Su8InstantonComplex.QcDelSum
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
set_option Elab.async false
private lemma vs : ∀ i, ∑ u, qcVar i u = (4:ℤ) := by decide +kernel
private lemma gs : ∀ i, ∑ u, qcGen i u = (8:ℤ) := by decide +kernel
private lemma mass (p : QcIx) : (List.ofFn (qcSource p)).sum = 16 := by rw [List.sum_ofFn]; simp [qcSource,Finset.sum_add_distrib,vs,gs]
private theorem ofrep (l : List ℤ) (hl : l.length=8) : List.ofFn (qcRep l) = l := by
  apply List.ext_getElem (by simp [hl]); intro i hi hj; simp only [List.getElem_ofFn,qcRep,List.getD_eq_getElem _ _ hj]
private lemma rankZero (d : Bool) (w : QcWeight) (h : ∀ p : QcIx, qcSource p ≠ w) : Module.finrank ℂ (qcBlock d w) = 0 := by
  have emp : {p : QcIx | qcSource p = w} = ∅ := by ext p; simp [h p]
  rw [qcBlock,emp,Set.image_empty,Submodule.span_empty,finrank_bot]
lemma massZero (k : List ℤ) (hk : k.length = 8) (hs : k.sum ≠ 16) : qcRepRank true k = 0 := by
  apply rankZero; intro p e; apply hs; simpa only [e,ofrep _ hk] using mass p
private lemma vv (i u) : 0 ≤ qcVar i u ∧ qcVar i u ≤ 1 := by unfold qcVar qcInc; split <;> omega
private lemma gg (g u) : 0 ≤ qcGen g u ∧ qcGen g u ≤ 2 := by unfold qcGen; split_ifs <;> omega
private lemma g0 {g i} (h : qcGen g i = 0) : i.val = (rootPair g).1 := by unfold qcGen at h; split_ifs at h <;> omega
private lemma g4 {g i} (h : qcGen g i = 2) : i.val = (rootPair g).2 := by unfold qcGen at h; split_ifs at h <;> omega
private lemma same (p : QcIx) (i j : Fin 8) (h : (qcSource p i = 0 ∧ qcSource p j = 0) ∨ (qcSource p i = 4 ∧ qcSource p j = 4)) : i = j := by
  have A := vv (p.1.val 0) i; have B := vv (p.1.val 1) i; have C := gg p.2 i
  have D := vv (p.1.val 0) j; have E := vv (p.1.val 1) j; have F := gg p.2 j
  simp only [qcSource,Pi.add_apply] at h; apply Fin.ext
  rcases h with h|h; exact (g0 (g:=p.2) (i:=i) (by omega)).trans (g0 (g:=p.2) (i:=j) (by omega)).symm; exact (g4 (g:=p.2) (i:=i) (by omega)).trans (g4 (g:=p.2) (i:=j) (by omega)).symm
def double (k : List ℤ) := decide (∃ i j : Fin 8, i ≠ j ∧ ((qcRep k i=0 ∧ qcRep k j=0) ∨ (qcRep k i=4 ∧ qcRep k j=4)))
lemma doubleZero (k : List ℤ) (h : double k = true) : qcRepRank true k = 0 := by
  apply rankZero; intro p e; obtain ⟨i,j,ne,h⟩ := of_decide_eq_true h; exact ne (same p i j (e ▸ h))
private lemma emptyList (x : ℕ) (h : qcList (qcPack (qcRep (qcDec x))) = []) : qcRepRank false (qcDec x) = 0 := by
  apply rankZero; intro p e; have m := qc_list_cover p e; rw [h] at m; exact List.not_mem_nil m
private lemma exc : qcRepRank false (qcDec 101113334) = 0 := emptyList _ (by decide +kernel)
lemma excZero (k : List ℤ) (he : qcSort (qcRep k) = qcDec 101113334) : qcRepRank true k = 0 := by
  have h := qc_full_key_rank (qcRep k); rw [qcSort_eq,he] at h
  have z : Module.finrank ℂ (qcBlock false (qcRep k)) = 0 := h.trans exc
  unfold qcRepRank; rw [qc_erased_block]; exact Nat.eq_zero_of_le_zero ((Submodule.finrank_map_le _ _).trans z.le)
end E7Su8InstantonComplex.QcDelSum
