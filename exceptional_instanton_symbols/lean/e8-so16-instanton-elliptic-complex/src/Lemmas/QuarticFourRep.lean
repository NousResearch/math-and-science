import Lemmas.QuarticBlocks
namespace E8So16InstantonComplex
private abbrev W : Weight 4 := ![2,2,2,2,1,1,0,0]
private theorem gencheck : ∀ g : Fin 120, (quarticRelMass g 6).val = 0 → (quarticRelMass g 7).val = 0 → g = 118 := by decide +kernel
private theorem smallcheck : ∀ a : Fin 128, qbit a 4 = 0 → qbit a 5 = 0 → qbit a 6 = 0 → qbit a 7 = 0 → a.val < 8 := by decide +kernel
private lemma gen (c : QuarticFiber W) : c.val.2 = 118 := by
  have h (i : Fin 8) := congrArg Fin.val (congrFun c.2 i)
  apply gencheck <;> first | have e : qbit c.1.1.val.1 6 + qbit c.1.1.val.2 6 + (quarticRelMass c.1.2 6).val = 0 := h 6; omega | have e : qbit c.1.1.val.1 7 + qbit c.1.1.val.2 7 + (quarticRelMass c.1.2 7).val = 0 := h 7; omega
private lemma pair_small (c : QuarticFiber W) : c.1.1.val.1.val < 8 ∧ c.1.1.val.2.val < 8 := by
  have he (i : Fin 8) : qbit c.1.1.val.1 i + qbit c.1.1.val.2 i + (quarticRelMass 118 i).val = (W i).val := by rw [← gen c]; exact congrArg Fin.val (congrFun c.2 i)
  have facts : ∀ i : Fin 8, 4 ≤ i.val → (quarticRelMass 118 i).val = (W i).val := by decide +kernel
  have hb (i : Fin 8) (hi : 4 ≤ i.val) : qbit c.1.1.val.1 i = 0 ∧ qbit c.1.1.val.2 i = 0 := by have := he i; have := facts i hi; omega
  exact ⟨smallcheck _ (hb 4 (by decide)).1 (hb 5 (by decide)).1 (hb 6 (by decide)).1 (hb 7 (by decide)).1,smallcheck _ (hb 4 (by decide)).2 (hb 5 (by decide)).2 (hb 6 (by decide)).2 (hb 7 (by decide)).2⟩
private def ca : Fin 4 → Fin 128 := ![0,1,2,3]
private def cb : Fin 4 → Fin 128 := ![7,6,5,4]
private def col (j : Fin 4) : QuarticFiber W := ⟨(⟨(ca j,cb j), (by decide +kernel : ∀ k, ca k < cb k) j⟩,118), (by decide +kernel : ∀ k, quarticColWeight (⟨(ca k,cb k),(by decide +kernel : ∀ l, ca l < cb l) k⟩,118) = W) j⟩
private lemma cover : Function.Surjective col := by
  intro c
  obtain ⟨ha,hb⟩ := pair_small c
  let a : Fin 8 := ⟨_,ha⟩
  let b : Fin 8 := ⟨_,hb⟩
  have hc : ∀ a b : Fin 8, a < b → (∀ i : Fin 8, qbit (a.castLE (by decide)) i + qbit (b.castLE (by decide)) i + (quarticRelMass 118 i).val = (W i).val) → ∃ j, ca j = a.castLE (by decide) ∧ cb j = b.castLE (by decide) := by decide +kernel
  have hr (i : Fin 8) : qbit (a.castLE (by decide)) i + qbit (b.castLE (by decide)) i + (quarticRelMass 118 i).val = (W i).val := by rw [← gen c]; exact congrArg Fin.val (congrFun c.2 i)
  obtain ⟨j,hj,hk⟩ := hc a b c.1.1.2 hr
  exact ⟨j, Subtype.ext (Prod.ext (Subtype.ext (Prod.ext hj hk)) (gen c).symm)⟩
private def rr : Fin 4 → Fin 4 → Fin 128 := ![![0,1,7,30],![0,1,6,31],![0,2,5,31],![0,3,4,31]]
private def tup (j : Fin 4) : IncTuple 4 := ⟨rr j,Fin.strictMono_iff_lt_succ.mpr ((by decide +kernel : ∀ (k : Fin 4) (i : Fin 3), rr k i.castSucc < rr k i.succ) j)⟩
private def row (j : Fin 4) : QuarticRow false W := ⟨tup j,(by decide +kernel : ∀ k, quarticKeep false W (tup k)) j⟩
private theorem minor : ∀ i j, quarticBlockZ false W (row i) (col j) = if i=j then 1 else 0 := by decide +kernel
theorem quartic_rank_four_rep : ((quarticBlockZ false (![2,2,2,2,1,1,0,0] : Weight 4)).map (Int.cast : ℤ → ℂ)).rank = 4 := by
  let A := (quarticBlockZ false W).map (Int.cast : ℤ → ℂ)
  change A.rank = 4
  have he : A.submatrix row col = (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
    ext i j; change (quarticBlockZ false W (row i) (col j) : ℂ) = _
    rw [minor,Matrix.one_apply]; split <;> simp_all
  have hi := A.rank_submatrix_le row col
  rw [he,Matrix.rank_one,Fintype.card_fin] at hi
  exact le_antisymm (A.rank_le_card_width.trans ((Fintype.card_le_of_surjective col cover).trans_eq (Fintype.card_fin 4))) hi
end E8So16InstantonComplex
