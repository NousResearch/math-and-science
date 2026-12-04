import Lemmas.SignedTwistOrbit
namespace V7
private theorem smLift {p : ℕ} [Fact p.Prime] (T t : ℤ) (ht : |(t : ℝ)| < Real.sqrt p) (hT : |(T : ℝ)| < (p : ℝ) - Real.sqrt p) (hc : (T : ZMod p)^2 = (t : ZMod p)^2) : T = t ∨ T = -t := by
  have aux (u : ℤ) (hu : |(u : ℝ)| < Real.sqrt p) (hc' : (T : ZMod p) = (u : ZMod p)) : T = u := by
    have hr : |(u : ℝ) - T| < p := lt_of_le_of_lt (abs_sub _ _) (by linarith)
    have hi : |u-T| < (p:ℤ) := by exact_mod_cast hr
    have := Int.eq_zero_of_abs_lt_dvd ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hc') hi
    omega
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hc with h|h
  · exact Or.inl (aux t ht h)
  · exact Or.inr (aux (-t) (by simpa using ht) (by simpa using h))
private theorem smUnique {ι : Type*} [DecidableEq ι] (J : Finset ι) (T : ι → ℤ) {p : ℕ} (hp : 17 ≤ p) (hE : ∑ j ∈ J, T j ^ 2 ≤ (p:ℤ)^2) :
    (J.filter (fun j => (p : ℝ) - Real.sqrt p ≤ |(T j : ℝ)|)).card ≤ 1 := by
  classical
  have hpR : (17 : ℝ) ≤ p := by exact_mod_cast hp
  have hS : Real.sqrt p ≤ (p:ℝ)/4 := Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [mul_nonneg (show (0:ℝ) ≤ p by positivity) (show (0:ℝ) ≤ p-16 by linarith)]⟩
  apply Finset.card_le_one.mpr
  intro i hi j hj
  by_contra hn
  obtain ⟨hiJ, hiB⟩ := Finset.mem_filter.mp hi
  obtain ⟨hjJ, hjB⟩ := Finset.mem_filter.mp hj
  have sub : {i,j} ⊆ J := by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl|rfl <;> assumption
  have H := Finset.sum_le_sum_of_subset_of_nonneg (f := fun x => T x ^ 2) sub (fun _ _ _ => sq_nonneg _)
  simp [hn] at H
  have HE : (T i : ℝ)^2 + (T j : ℝ)^2 ≤ (p:ℝ)^2 := by exact_mod_cast H.trans hE
  have sqb (x : ℤ) (hx : (p : ℝ) - Real.sqrt p ≤ |(x : ℝ)|) : (3*(p:ℝ)/4)^2 ≤ (x : ℝ)^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (show (0:ℝ) ≤ 3*p/4 by positivity) (show 3*(p:ℝ)/4 ≤ |(x : ℝ)| by linarith) 2
  nlinarith [sqb _ hiB, sqb _ hjB, sq_pos_of_pos (show (0:ℝ) < p by linarith)]

theorem signedMassOfResidues (p : ℕ) [Fact p.Prime] (hp : 17 ≤ p) (t : ℤ) (ht : |(t : ℝ)| < Real.sqrt p) (J : Finset (ZMod p)) (hJ : ∀ j ∈ J, j ≠ 0 ∧ j ≠ 1728 ∧ ∃ a b : ZMod p, disc a b ≠ 0 ∧ jInv a b = j ∧ (hasse p a b)^2 = (t : ZMod p)^2) : ∃ S : Finset (ZMod p × ZMod p), ((J.card : ℝ)-1)*((p : ℝ)-1)/2 ≤ (S.card : ℝ) ∧ ∀ z ∈ S, z.1 ≠ 0 ∧ z.2 ≠ 0 ∧ disc z.1 z.2 ≠ 0 ∧ traceZ p z.1 z.2 = t := by
  classical
  have hp2 : 2 < p := by omega
  have hpm : 1 ≤ p := by omega
  have orb (j) (hj : j ∈ J) : ∃ (T : ℤ) (O : Finset (ZMod p × ZMod p)), (T : ZMod p)^2 = (t : ZMod p)^2 ∧ O.card = p-1 ∧ (∀ z ∈ O, z.1 ≠ 0 ∧ z.2 ≠ 0 ∧ disc z.1 z.2 ≠ 0 ∧ jInv z.1 z.2 = j ∧ (traceZ p z.1 z.2)^2 = T^2) ∧ ((T = t ∨ T = -t) → ∃ U ⊆ O, 2 * U.card = p-1 ∧ ∀ z ∈ U, traceZ p z.1 z.2 = t) := by
    obtain ⟨hj0,hj17,a,b,hd,hab,hs⟩ := hJ j hj
    have ha : a ≠ 0 := by rintro rfl; apply hj0; rw [← hab]; simp [jInv]
    have hb : b ≠ 0 := by
      rintro rfl; apply hj17; rw [← hab, jInv, div_eq_iff hd]; unfold disc; ring
    obtain ⟨O,hcard,hprop,hpick⟩ := signedTwistOrbit p hp2 a b ha hb hd
    refine ⟨traceZ p a b,O, by rwa [traceCoefficient p hp2],hcard,?_,hpick t⟩
    intro z hz; simpa only [← hab] using hprop z hz
  choose! T O hmod hcard hprop hpick using orb
  have hdis : (J : Set _).PairwiseDisjoint O := by
    intro i hi j hj hij
    refine Finset.disjoint_left.mpr fun z hzi hzj => hij ?_
    exact (hprop i hi z hzi).2.2.2.1.symm.trans (hprop j hj z hzj).2.2.2.1
  let E (z : ZMod p × ZMod p) := traceZ p z.1 z.2 ^ 2
  have hE (j) (hj : j ∈ J) : (∑ z ∈ O j, E z) = T j ^ 2 * ((p:ℤ)-1) := by
    calc (∑ z ∈ O j, E z) = ∑ _z ∈ O j, T j ^ 2 := Finset.sum_congr rfl fun z hz => (hprop j hj z hz).2.2.2.2
         _ = _ := by simp [hcard j hj, Nat.cast_sub hpm, mul_comm]
  have htotal : ∑ j ∈ J, T j^2 ≤ (p:ℤ)^2 := by
    apply le_of_mul_le_mul_right (a := (p:ℤ)-1) _ (by omega)
    calc (∑ j ∈ J, T j^2)*((p:ℤ)-1) = ∑ j ∈ J, ∑ z ∈ O j, E z := by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j hj => (hE j hj).symm
         _ = ∑ z ∈ J.biUnion O, E z := (Finset.sum_biUnion hdis).symm
         _ ≤ ∑ z, E z := Finset.sum_le_univ_sum_of_nonneg fun z => sq_nonneg _
         _ = _ := by simpa only [E, Fintype.sum_prod_type] using traceMoment p hp2
  let B := J.filter (fun j => (p : ℝ) - Real.sqrt p ≤ |(T j : ℝ)|)
  let G := J \ B
  have hbad : B.card ≤ 1 := smUnique J T hp htotal
  have hg (j) (hj : j ∈ G) : j ∈ J := (Finset.mem_sdiff.mp hj).1
  have sel (j) (hj : j ∈ G) : ∃ U ⊆ O j, 2 * U.card = p-1 ∧ ∀ z ∈ U, traceZ p z.1 z.2 = t := by
    apply hpick j (hg j hj)
    apply smLift _ _ ht _ (hmod j (hg j hj))
    apply lt_of_not_ge; intro h; exact (Finset.mem_sdiff.mp hj).2 (Finset.mem_filter.mpr ⟨hg j hj,h⟩)
  choose! U hsub hU htrace using sel
  have disU : (G : Set _).PairwiseDisjoint U := by
    intro i hi j hj hij
    exact Finset.disjoint_left.mpr fun z hzi hzj => (Finset.disjoint_left.mp (hdis (hg i hi) (hg j hj) hij)) (hsub i hi hzi) (hsub j hj hzj)
  refine ⟨G.biUnion U, ?_, ?_⟩
  · have cG := Finset.card_sdiff_add_card_eq_card (show B ⊆ J from Finset.filter_subset _ _)
    change G.card + B.card = J.card at cG
    have cG' : (J.card:ℝ)-1 ≤ G.card := by exact_mod_cast (show (J.card:ℤ)-1 ≤ G.card by omega)
    have cS : 2 * (G.biUnion U).card = G.card * (p-1) := by
      rw [Finset.card_biUnion disU, Finset.mul_sum]
      calc (∑ i ∈ G, 2 * (U i).card) = ∑ _i ∈ G, (p-1) := Finset.sum_congr rfl hU
           _ = _ := by simp
    have cS' : 2 * ((G.biUnion U).card:ℝ) = (G.card:ℝ) * ((p:ℝ)-1) := by
      simpa only [Nat.cast_mul, Nat.cast_sub hpm, Nat.cast_one, Nat.cast_ofNat] using congrArg (fun n : ℕ => (n:ℝ)) cS
    linarith [mul_le_mul_of_nonneg_right cG' (show (0:ℝ) ≤ p-1 by exact_mod_cast (show (0:ℤ) ≤ p-1 by omega))]
  · intro z hz; obtain ⟨j,hj,hz⟩ := Finset.mem_biUnion.mp hz
    obtain ⟨h1,h2,h3,_⟩ := hprop j (hg j hj) z (hsub j hj hz)
    exact ⟨h1,h2,h3,htrace j hj z hz⟩
end V7
