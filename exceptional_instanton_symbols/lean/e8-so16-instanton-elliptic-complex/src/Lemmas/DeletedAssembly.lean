import Lemmas.DeletedOrbitCount
namespace E8So16InstantonComplex
open private pairbound eqc ct from Lemmas.QuarticSupport
private lemma dist (a b : Fin 128) (h : a < b) : 2 ≤ ∑ i, (if qbit a i = qbit b i then 0 else 1 : ℕ) := by
  have p := pairbound a b h
  have s : (∑ i, eqc (qbit a i) (qbit b i)) + (∑ i, (if qbit a i = qbit b i then 0 else 1 : ℕ)) = 8 := by
    rw [← Finset.sum_add_distrib]; calc
      _ = ∑ _ : Fin 8, (1:ℕ) := Finset.sum_congr rfl fun i _ => by by_cases he : qbit a i = qbit b i <;> simp [eqc,he]
      _ = 8 := by simp
  dsimp only [ct] at p; omega
private def mixed (n : ℕ) := if n=1 ∨ n=2 then 1 else 0
private def dd (a b : ℕ) := if a=b then 0 else 1
private theorem loc : ∀ a b c : Fin 2, dd a b + dd a c + dd b c = 2 * mixed (a.val+b.val+c.val) := by decide +kernel
private theorem qzero : ∀ i : Fin 8, qbit 0 i = 0 := by decide +kernel
def delMixed (w : Weight 4) := ∑ i, mixed (w i).val
private lemma mass_if_zero (t : IncTuple 4) (hz : t.val 0 = 0) (i : Fin 8) : mass t i = qbit (t.val 1) i + qbit (t.val 2) i + qbit (t.val 3) i := by
  change (∑ j : Fin 4, qbit (t.val j) i) = _; rw [Fin.sum_univ_four,hz,qzero,zero_add]
private theorem restrictions (t : IncTuple 4) (w : Weight 4) (hw : ∀ i, mass t i = (w i).val) (j : Fin 4) (hj : t.val j = 0) : (∀ i, w i ≠ 4) ∧ 3 ≤ delMixed w := by
  have h0 : t.val 0 = 0 := le_antisymm (hj ▸ t.2.monotone (Fin.zero_le j)) (Fin.zero_le _)
  let a := t.val 1; let b := t.val 2; let c := t.val 3
  have hb (s : Fin 128) (i : Fin 8) : qbit s i < 2 := Nat.mod_lt _ (by decide)
  have he (i : Fin 8) : (w i).val = qbit a i + qbit b i + qbit c i := (hw i).symm.trans (mass_if_zero _ h0 i)
  constructor
  · intro i e; have h := he i; rw [e] at h; change 4 = _ at h; have := hb a i; have := hb b i; have := hb c i; omega
  · have ab := dist a b (t.2 (by decide : (1:Fin 4)<2)); have bc := dist b c (t.2 (by decide : (2:Fin 4)<3)); have ac := dist a c (t.2 (by decide : (1:Fin 4)<3))
    have heq : ∑ i, (dd (qbit a i) (qbit b i) + dd (qbit a i) (qbit c i) + dd (qbit b i) (qbit c i)) = ∑ i, 2 * mixed (w i).val := Finset.sum_congr rfl fun i _ => (he i) ▸ loc ⟨_,hb a i⟩ ⟨_,hb b i⟩ ⟨_,hb c i⟩
    simp only [Finset.sum_add_distrib,← Finset.mul_sum,dd] at heq; unfold delMixed; omega
def delVacuous (w : Weight 4) := (∃ i, w i = 4) ∨ delMixed w < 3
instance (w : Weight 4) : Decidable (delVacuous w) := by unfold delVacuous; infer_instance
lemma deletedRank_vacuous (w : Weight 4) (h : delVacuous w) : qRank true w = qRank false w := by
  have he : quarticKeep true w = quarticKeep false w := by
    funext t; apply propext; constructor
    · intro p; exact ⟨Or.inl rfl,p.2⟩
    · intro p; refine ⟨Or.inr (fun j hj => ?_),p.2⟩
      obtain ⟨hn,hs⟩ := restrictions t w p.2 j hj
      rcases h with ⟨i,hi⟩|hm
      · exact hn i hi
      · omega
  unfold qRank; rw [quartic_rank_filtered,quartic_rank_filtered,he]
private theorem ax_bound : ∀ a : Fin 128, a ≠ 0 → 2 ≤ ∑ i, qbit a i := by decide +kernel
private theorem rel_bound : ∀ g : Fin 120, 6 ≤ ∑ i, (quarticRelMass g i).val := by decide +kernel
def delMass (w : Weight 4) := ∑ i, (w i).val
lemma deletedRank_lowMass (w : Weight 4) (h : delMass w < 10) : qRank true w = 0 := by
  have hw (c : QuarticFiber w) : c.val.1.val.1 = 0 := by
    obtain ⟨⟨⟨⟨a,b⟩,hab⟩,g⟩,hc⟩ := c
    by_contra hn
    have hb : b ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le a) hab)
    have e : delMass w = (∑ i, qbit a i) + (∑ i, qbit b i) + ∑ i, (quarticRelMass g i).val := by rw [← hc]; simp [delMass,quarticColWeight,Finset.sum_add_distrib]
    have := ax_bound a hn; have := ax_bound b hb; have := rel_bound g; omega
  have hz : (quarticBlockZ true w).map (Int.cast : ℤ → ℂ) = 0 := by
    ext r c; have hn : ∀ j, r.val.val j ≠ 0 := r.2.1.resolve_left (by decide)
    change (quarticEntryZ r.val c.val.1.val.1 c.val.1.val.2 c.val.2 : ℂ) = 0
    simp [hw c,quarticEntryZ,pairAltZ,axisDeltaZ,hn]
  unfold qRank; rw [hz,Matrix.rank_zero]
theorem deleted_total_of_sorted (h : ∀ w : Weight 4, Monotone w → quarticPredict w ≠ 0 → qRank true w = deletedPredict w) : blockTotal 4 true = 936844 := by
  rw [blockTotal_quartic]; refine (Finset.sum_congr rfl fun w _ => ?_).trans deletedPredict_total
  by_cases hz : quarticPredict w = 0
  · simp [quartic_rank_outside true w hz,deletedPredict,hz]
  · let p := Tuple.sort w
    exact (quartic_perm_rank p true w).symm.trans ((h _ (Tuple.monotone_sort w) (by rwa [predict_perm])).trans (deletedPredict_perm w p))
end E8So16InstantonComplex
