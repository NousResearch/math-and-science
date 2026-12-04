import Lemmas.MarkedOrbitMax
namespace V7
theorem markedMassBound {p : ℕ} [Fact p.Prime] (hp : 3<p) (C : ℝ) (mass : ∀ h ∈ window p, ∃ S : Finset (ZMod p × ZMod p), C*((p:ℝ)-1)/2 ≤ (S.card:ℝ) ∧ ∀ z ∈ S, z.1 ≠ 0 ∧ z.2 ≠ 0 ∧ disc z.1 z.2 ≠ 0 ∧ traceZ p z.1 z.2 = (p:ℤ)+1-h) (v : ZMod p) (hv : ¬IsSquare v) : ∃ a ∈ ({1,v}:Finset (ZMod p)), ((window p).card:ℝ)*C/2 ≤ ((fiber p a).card:ℝ) := by
  classical
  let S (h : ℕ) := (Finset.univ : Finset (ZMod p × ZMod p)).filter (fun z => z.2 ≠ 0 ∧ disc z.1 z.2 ≠ 0 ∧ traceZ p z.1 z.2 = (p:ℤ)+1-h)
  have low (h) (hh : h ∈ window p) : C*((p:ℝ)-1)/2 ≤ ((S h).card:ℝ) := by
    obtain ⟨U,hu,hU⟩ := mass h hh
    apply hu.trans; exact_mod_cast Finset.card_le_card (show U ⊆ S h from fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hU z hz).2⟩)
  have disj : ((window p):Set ℕ).PairwiseDisjoint S := by
    intro h _ k _ hne; apply Finset.disjoint_left.mpr; intro z hz h'z
    have H := (Finset.mem_filter.mp (show z∈S h from hz)).2.2.2
    have H' := (Finset.mem_filter.mp (show z∈S k from h'z)).2.2.2
    exact hne (by omega)
  let D := (Finset.univ : Finset (ZMod p)).erase 0
  let B := D.sigma (fiber p)
  let f (z : Σ _ : ZMod p, ZMod p) := unmark z.1 z.2
  have sub : (window p).biUnion S ⊆ B.image f := by
    intro z hz; obtain ⟨h,hh,hz⟩ := Finset.mem_biUnion.mp hz
    obtain ⟨hb,hd,ht⟩ := (Finset.mem_filter.mp hz).2
    obtain ⟨a,ha,b,hb',e⟩ := markedTranslate hp z.1 z.2 hb hd h hh ht
    exact Finset.mem_image.mpr ⟨⟨a,b⟩, Finset.mem_sigma.mpr ⟨Finset.mem_erase.mpr ⟨ha,Finset.mem_univ _⟩,hb'⟩,e⟩
  let M := max (fiber p 1).card (fiber p v).card
  have upper : (∑ h ∈ window p, (S h).card) ≤ D.card*M := by
    rw [← Finset.card_biUnion disj]
    calc _ ≤ (B.image f).card := Finset.card_le_card sub
         _ ≤ B.card := Finset.card_image_le
         _ = ∑ a ∈ D, (fiber p a).card := Finset.card_sigma ..
         _ ≤ _ := Finset.sum_le_card_nsmul D _ M (fun a ha => markedOrbitMax v hv a (Finset.mem_erase.mp ha).1)
  have DD : (D.card:ℝ) = (p:ℝ)-1 := by rw [Finset.cast_card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,ZMod.card]
  have HH : ((window p).card:ℝ) * (C*((p:ℝ)-1)/2) ≤ ((p:ℝ)-1)*M := by
    have e := Finset.sum_le_sum low
    rw [Finset.sum_const,nsmul_eq_mul] at e
    have up : (∑ h ∈ window p, ((S h).card:ℝ)) ≤ (D.card:ℝ)*M := by exact_mod_cast upper
    rw [DD] at up; exact e.trans up
  have hp' : (3:ℝ)<p := by exact_mod_cast hp
  have hb : ((window p).card:ℝ)*C/2 ≤ M := by
    apply le_of_mul_le_mul_left (a:=(p:ℝ)-1) _ (by linarith)
    linarith only [HH]
  rcases max_choice (fiber p 1).card (fiber p v).card with e|e
  · exact ⟨1,by simp,by simpa only [M,e] using hb⟩
  · exact ⟨v,by simp,by simpa only [M,e] using hb⟩
end V7
