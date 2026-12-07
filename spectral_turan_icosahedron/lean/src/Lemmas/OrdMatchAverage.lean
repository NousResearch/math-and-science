import Lemmas.OrdSeparatedScore
open scoped Classical
noncomputable section
private theorem ordMaxMean {α : Type*} (P : Fin 3 → Finset α) (hP : ∀ i, (P i).Nonempty) (s : Fin 3 → α → ℝ) (M : ℝ) (h : ∀ x : Fin 3 → α, (∀ i, x i ∈ P i) → (∑ i, s i (x i)) ≤ M) : (∑ i, (∑ v ∈ P i, s i v)/(P i).card) ≤ M := by
  choose x hx hm using fun i => (P i).exists_max_image (s i) (hP i)
  apply le_trans (Finset.sum_le_sum (g:=fun i => s i (x i)) ?_) (h x hx)
  intro i _; apply (div_le_iff₀ (by exact_mod_cast Finset.card_pos.mpr (hP i))).mpr
  simpa [mul_comm] using Finset.sum_le_sum (s:=P i) (fun v hv => hm i v hv)

theorem icoOrdMatchAverage {n : ℕ} (G : SimpleGraph (Fin n)) (c : Fin n → Fin 3) (R U : Finset (Fin n)) (hu : U ⊆ R) (D : ℝ) (hf : icoFree G) (hed : ∀ v ∉ R, icoEdDeg G c v ≤ D) (A : Fin 3 → Finset (Fin n)) (small : Fin 3) (hnone : A small = ∅) (hmarks : ∀ i, ∀ v ∈ A i, ∃ w ∈ icoPart c i\R, G.Adj v w) (hA : ∀ i, A i ⊆ icoPart c i\R) (hn : ∀ i, (icoPart c i\R).Nonempty) : let P := fun i => icoPart c i\R; (∑ i, (2*(∑ v ∈ P i, ((icoMask G U v).card : ℝ)) + (A i).card - 2*U.card*((2:ℝ)^U.card*(12*(⌊D⌋₊+1)))) / (P i).card) ≤ 4*U.card+4 := by
  intro P
  let lev := 12*(⌊D⌋₊+1)
  let bad (i : Fin 3) (v : Fin n) := (icoMaskFiber G U (P i) v).card ≤ lev
  let mark (i : Fin 3) (v : Fin n) : ℕ := if v ∈ A i then 1 else 0
  let noise (i : Fin 3) (v : Fin n) : ℕ := if bad i v then 1 else 0
  let val (i : Fin 3) (v : Fin n) := 2*(icoMask G U v).card + mark i v
  let s (i : Fin 3) (v : Fin n) : ℝ := val i v - 2*(U.card:ℝ)*noise i v
  let M := (4:ℝ)*U.card+4
  have h (x : Fin 3 → Fin n) (hx : ∀ i, x i ∈ P i) : (∑ i, s i (x i)) ≤ M := by
    have H := icoOrdSeparatedScore G c R U hu D hf hed A small hnone hmarks x hx
    change (∑ i, val i (x i)) ≤ 4*U.card+4+2*U.card*(∑ i, noise i (x i)) at H
    have HR : (∑ i, (val i (x i):ℝ)) ≤ M+2*U.card*(∑ i, (noise i (x i):ℝ)) := by dsimp only [M]; exact_mod_cast H
    simpa [s,Finset.sum_sub_distrib,←Finset.mul_sum,sub_le_iff_le_add] using HR
  have am := ordMaxMean P hn s M h
  apply le_trans (Finset.sum_le_sum (g:=fun i => (∑ v ∈ P i, s i v)/(P i).card) ?_) am
  intro i _; apply div_le_div_of_nonneg_right _ (by positivity)
  have cm : (∑ v ∈ P i, (mark i v:ℝ)) = (A i).card := by simp [mark]; exact congrArg Finset.card (Finset.inter_eq_right.mpr (hA i))
  have cn : (∑ v ∈ P i, (noise i v:ℝ)) ≤ (2:ℝ)^U.card*(12*((⌊D⌋₊:ℝ)+1)) := by
    have H := icoSmallMaskCard G U (P i) (lev+1)
    simp only [Nat.lt_succ_iff,Nat.add_sub_cancel] at H
    change ((P i).filter (bad i)).card ≤ 2^U.card*lev at H
    have eq : (∑ v ∈ P i, (noise i v:ℝ)) = (((P i).filter (bad i)).card:ℝ) := by simp [noise]; exact Finset.sum_boole ..
    rw [eq]; dsimp only [lev] at H; exact_mod_cast H
  have ev : (∑ v ∈ P i, s i v) = 2*(∑ v ∈ P i, ((icoMask G U v).card:ℝ))+(A i).card-2*(U.card:ℝ)*(∑ v ∈ P i, (noise i v:ℝ)) := by
    simp only [s,val,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum,cm]
  nlinarith only [ev,mul_le_mul_of_nonneg_left cn (by positivity : 0 ≤ 2*(U.card:ℝ))]
