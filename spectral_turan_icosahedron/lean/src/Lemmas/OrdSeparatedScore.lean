import Lemmas.OrdThreeMatch
open scoped Classical
noncomputable section
private theorem ordMaskSum {n} (G : SimpleGraph (Fin n)) (U : Finset (Fin n)) (x : Fin 3 → Fin n) : (∑ i, (icoMask G U (x i)).card) ≤ 2*U.card + (U.filter (fun v => ∀ i, G.Adj v (x i))).card := by
  have h (v : Fin n) : (∑ i, if G.Adj v (x i) then 1 else 0 : ℕ) ≤ 2 + (if ∀ i, G.Adj v (x i) then 1 else 0) := by
    rw [Fin.sum_univ_three]; by_cases H : ∀ i, G.Adj v (x i)
    · simp [H]
    · simp only [ite_eq_right H,add_zero]; have h : ¬(G.Adj v (x 0) ∧ G.Adj v (x 1) ∧ G.Adj v (x 2)) := by rintro ⟨h0,h1,h2⟩; apply H; intro i; fin_cases i <;> assumption
      split_ifs <;> simp_all
  have H := Finset.sum_le_sum (s:=U) (fun v _ => h v)
  rw [Finset.sum_comm] at H
  simpa only [icoMask,Finset.sum_boole,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,Nat.cast_id,Nat.mul_comm U.card 2] using H

theorem icoOrdSeparatedScore {n : ℕ} (G : SimpleGraph (Fin n)) (c : Fin n → Fin 3) (R U : Finset (Fin n)) (hu : U ⊆ R) (D : ℝ) (hf : icoFree G) (hed : ∀ v ∉ R, icoEdDeg G c v ≤ D) (A : Fin 3 → Finset (Fin n)) (small : Fin 3) (hnone : A small = ∅) (hmarks : ∀ i, ∀ v ∈ A i, ∃ w ∈ icoPart c i\R, G.Adj v w) (x : Fin 3 → Fin n) (hx : ∀ i, x i ∈ icoPart c i\R) : let bad (i : Fin 3) := (icoMaskFiber G U (icoPart c i\R) (x i)).card ≤ 12*(⌊D⌋₊+1); (∑ i, (2*(icoMask G U (x i)).card + (if x i ∈ A i then 1 else 0) : ℕ)) ≤ 4*U.card+4+2*U.card*(∑ i, if bad i then 1 else 0) := by
  intro bad
  let S := U.filter (fun v => ∀ i, G.Adj v (x i))
  let marks := ∑ i, (if x i ∈ A i then 1 else 0 : ℕ)
  have cap : marks ≤ 2 := by
    have H : ∀ i, (if x i ∈ A i then 1 else 0 : ℕ) ≤ if i = small then 0 else 1 := by intro i; by_cases eq : i = small; subst i; simp [hnone]; simp [eq]; split_ifs <;> omega
    have sum := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => H i)
    have sm : (∑ i : Fin 3, if i = small then (0:ℕ) else 1) = 2 := by fin_cases small <;> decide
    exact sum.trans sm.le
  have point := ordMaskSum G U x
  change _ ≤ 2*U.card+S.card at point
  rw [Finset.sum_add_distrib,←Finset.mul_sum]
  change 2*_+marks ≤ _
  by_cases good : ∀ i, ¬bad i
  · have H (a : Fin 3) : S.card ≤ 2 ∧ (1 < S.card → ∀ w ∈ icoPart c a\R, ¬G.Adj (x a) w) := by
      have choose : ∀ a : Fin 3, ∃ b e : Fin 3, b ≠ a ∧ e ≠ a ∧ e ≠ b := by decide
      obtain ⟨b,e,hb,he,hbe⟩ := choose a
      exact icoOrdMaskEndpoint G c R U hu D hf hed a b e hb he hbe x hx (fun i => lt_of_not_ge (good i))
    by_cases two : 1 < S.card
    · have nom (i) : x i ∉ A i := by intro hi; obtain ⟨w,hw,ha⟩ := hmarks _ _ hi; exact (H i).2 two w hw ha
      have z : marks = 0 := by simp [marks,nom]
      have := (H 0).1; omega
    · omega
  · push Not at good; obtain ⟨i,hi⟩ := good
    have H : (1:ℕ) ≤ ∑ j, if bad j then 1 else 0 := by simpa [hi] using (Finset.single_le_sum (f:=fun j => if bad j then (1:ℕ) else 0) (fun j _ => Nat.zero_le _) (Finset.mem_univ i))
    have HS : S.card ≤ U.card := Finset.card_filter_le ..
    have H' := Nat.mul_le_mul_left (2*U.card) H
    omega
