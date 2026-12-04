import Lemmas.TripleRdv
namespace RendezvousKSets
variable {n : ℕ} {α : Type} [Fintype α]
/-- A nonzero output of a weighted DFA started uniformly on C is observable
    at depth strictly less than the number of states. -/
theorem rdv3_short_observable (A : DFA n α) (C : Finset (Fin n)) (F : Fin n → ℚ)
    (hex : ∃ w : List α, (∑ q ∈ C, F (applyWord A w q)) ≠ 0) :
    ∃ w : List α, w.length < n ∧ (∑ q ∈ C, F (applyWord A w q)) ≠ 0 := by
  classical
  let P (k : ℕ) := ∃ w : List α, w.length = k ∧ (∑ q ∈ C, F (applyWord A w q)) ≠ 0
  obtain ⟨w₀,h₀⟩ := hex
  have ex : ∃ k, P k := ⟨_,w₀,rfl,h₀⟩
  obtain ⟨w,hw,hnz⟩ := Nat.find_spec ex
  have hmin (v : List α) (hv : v.length < w.length) : (∑ q ∈ C, F (applyWord A v q)) = 0 := by
    by_contra hn
    have h := Nat.find_min' ex (m := v.length) (show P v.length from ⟨v,rfl,hn⟩)
    omega
  let J := Fin (w.length+1)
  let V (i : J) : Fin n → ℚ := fun z => ((C.filter (fun q => applyWord A (w.take i.val) q = z)).card : ℚ)
  let T (j : J) : (Fin n → ℚ) →ₗ[ℚ] ℚ := ∑ z : Fin n, F (applyWord A (w.drop j.val) z) • LinearMap.proj z
  have eval (i j : J) : T j (V i) = ∑ q ∈ C, F (applyWord A (w.take i.val ++ w.drop j.val) q) := by
    rw [show T j (V i) = ∑ z : Fin n, F (applyWord A (w.drop j.val) z) * V i z by simp [T, LinearMap.sum_apply]]
    rw [← Finset.sum_fiberwise C (applyWord A (w.take i.val)) (fun q => F (applyWord A (w.take i.val ++ w.drop j.val) q))]
    apply Finset.sum_congr rfl
    intro z _
    rw [Finset.sum_congr rfl (g := fun _ => F (applyWord A (w.drop j.val) z)) (fun q hq => by rw [applyWord_append, (Finset.mem_filter.mp hq).2])]
    simp [V, mul_comm]
  have diag (i : J) : T i (V i) ≠ 0 := by rw [eval, List.take_append_drop]; exact hnz
  have lower (i j : J) (hij : i < j) : T j (V i) = 0 := by
    rw [eval]; apply hmin
    have h1 : i.val ≤ w.length := by have := i.isLt; omega
    have h2 : j.val ≤ w.length := by have := j.isLt; omega
    have h3 : i.val < j.val := hij
    simp only [List.length_append, List.length_take, List.length_drop, min_eq_left h1]; omega
  have hind : LinearIndependent ℚ V := by
    apply Fintype.linearIndependent_iff.mpr
    intro g hg i
    by_contra hgi
    let B := Finset.univ.filter (fun j : J => g j ≠ 0)
    have hb : B.Nonempty := ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hgi⟩⟩
    let j := B.max' hb
    have hj : g j ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem B hb)).2
    have eq := congrArg (T j) hg
    simp only [map_sum,map_smul,smul_eq_mul,map_zero] at eq
    rw [Finset.sum_eq_single j] at eq
    · exact (mul_ne_zero hj (diag j)) eq
    · intro k _ hkj
      by_cases h : g k = 0
      · simp [h]
      · have hk : k ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
        have hle : k ≤ j := Finset.le_max' B k hk
        simp [lower k j (lt_of_le_of_ne hle hkj)]
    · simp
  have hc := hind.fintype_card_le_finrank
  refine ⟨w,?_,hnz⟩
  simpa [J,Module.finrank_pi] using hc

/-- At exactly half-rank a short prepended word unbalances the fibers. -/
theorem rdv3_half_rank (A : DFA n α) (hs : IsSynchronizing A) (C : Finset (Fin n))
    (hc : 3 ≤ C.card) (hC : ∀ a x, x ∈ C → A.step a x ∈ C) (u : List α)
    (hhalf : C.card = 2 * (C.image (applyWord A u)).card) : HasRendezvous A 3 (u.length + (n-1)) := by
  classical
  let I := C.image (applyWord A u)
  have hi : C.card = 2*I.card := hhalf
  obtain ⟨w,z,hw⟩ := hs
  let x := applyWord A u z
  let F (q : Fin n) : ℚ := if applyWord A u q = x then I.card - (1:ℚ) else -1
  have hne : (∑ q ∈ C, F (applyWord A w q)) ≠ 0 := by
    have hp : (1:ℚ) < I.card := by exact_mod_cast (show 1 < I.card by omega)
    have hpc : (0:ℚ) < C.card := by exact_mod_cast (show 0 < C.card by omega)
    simp [F,hw,x]; nlinarith [mul_pos hpc (sub_pos.mpr hp)]
  obtain ⟨v,hv,hd⟩ := rdv3_short_observable A C F ⟨w,hne⟩
  let g := applyWord A (v++u)
  let D (q : Fin n) := (C.filter (fun z => g z = q)).card
  have gt : ∃ q ∈ I, 3 ≤ D q := by
    by_contra! hcap
    have hmap (z : Fin n) (hz : z ∈ C) : g z ∈ I := Finset.mem_image.mpr ⟨_,rdv3_word_closed A hC v hz, (applyWord_append A v u z).symm⟩
    have mass : C.card = ∑ q ∈ I, D q := Finset.card_eq_sum_card_fiberwise hmap
    have fat (q : Fin n) (hq : q ∈ I) : D q = 2 := by
      by_contra hn
      have h := Finset.sum_lt_sum (s := I) (f := D) (g := fun _ => (2:ℕ)) (fun q hq => Nat.le_of_lt_succ (hcap q hq)) ⟨q,hq,by have := hcap q hq; omega⟩
      simp only [← mass,Finset.sum_const, nsmul_eq_mul,Nat.cast_id,hi,Nat.mul_comm,lt_self_iff_false] at h
    have hx : x ∈ I := by
      obtain ⟨z₀,hz₀⟩ := Finset.card_pos.mp (by omega : 0 < C.card)
      exact Finset.mem_image.mpr ⟨_,rdv3_word_closed A hC w hz₀,by simp [hw,x]⟩
    apply hd
    calc (∑ q ∈ C, F (applyWord A v q)) = ∑ q ∈ C, ((if g q = x then (I.card:ℚ) else 0) - 1) := by
            apply Finset.sum_congr rfl; intro q _; simp only [F,g,applyWord_append]; split <;> simp
         _ = 0 := by
           rw [Finset.sum_sub_distrib,Finset.sum_ite]
           simp [show (C.filter (fun z => g z = x)).card = 2 from fat x hx,hi]
  obtain ⟨q,_,hq⟩ := gt
  refine ⟨v++u,q,by simp; omega,hq.trans (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ C)))⟩
end RendezvousKSets
