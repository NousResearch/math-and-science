import Lemmas.FurediSplit
import Lemmas.FurediPivot
open scoped Classical
private theorem smallEdge {n r} (G : SimpleGraph (Fin n)) (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i) (S : Finset (Fin n)) (c : Fin n → Fin r) : icoEdgeMass G x S + icoMonoMass G x c S ≤ 2*(icoMass x S)^2 := by
  unfold icoEdgeMass icoMonoMass icoMass; rw [two_mul,pow_two,Finset.sum_mul]; simp only [Finset.mul_sum]; apply add_le_add <;> apply Finset.sum_le_sum <;> intro i hi <;> apply Finset.sum_le_sum <;> intro j hj <;> split_ifs <;> first | exact le_rfl | exact mul_nonneg (hx _) (hx _)

theorem icoFurediStable (r : ℕ) (hr : 0 < r) (ε : ℝ) (hε : 0 < ε) : ∃ η : ℝ, 0 < η ∧ ∀ {n : ℕ} (G : SimpleGraph (Fin n)) (x : Fin n → ℝ) (hx : ∀ v, 0 ≤ x v) (S : Finset (Fin n)), icoMass x S ≤ 1 → icoWeightClique G x (r+1) S ≤ η → ∃ d : Fin n → Fin r, icoEdgeMass G x S + icoMonoMass G x d S ≤ (1-1/(r:ℝ))*(icoMass x S)^2 + ε := by
  induction r,hr using Nat.le_induction generalizing ε with
  | base =>
    refine ⟨ε/2, by positivity, ?_⟩
    intro n G x hx S hM hc
    refine ⟨fun _ => 0,?_⟩
    have he : icoWeightClique G x 2 S = icoEdgeMass G x S := by simp [icoWeightClique,icoEdgeMass,Finset.sum_filter,Finset.mul_sum,mul_ite]
    change icoWeightClique G x 2 S ≤ ε/2 at hc; rw [he] at hc; unfold icoEdgeMass at hc
    simp [icoEdgeMass,icoMonoMass]; linarith
  | succ r hr ih =>
    obtain ⟨t,ht,ih⟩ := ih (ε/2) (by positivity)
    refine ⟨t*ε/4,by positivity,?_⟩; intro n G x hx S hs hc
    have H : icoWeightClique G x ((r+1)+1) S / t ≤ ε/4 := (div_le_iff₀ ht).2 (by linarith)
    have rp : 1 ≤ ((r+1:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ r+1 by omega)
    have cf : 0 ≤ 1 - 1/((r+1:ℕ):ℝ) := by have := (div_le_one (by linarith : 0 < ((r+1:ℕ):ℝ))).2 rp; linarith
    rcases icoFurediPivot (r:=r+1) G x hx S hs t ht with sm | ⟨v,hv,hl,hd⟩
    · let c : Fin n → Fin (r+1) := fun _ => 0
      refine ⟨c,?_⟩; have sm' := sm.trans H; have m0 : 0 ≤ icoMass x S := Finset.sum_nonneg fun i _ => hx i
      have sq := mul_le_mul_of_nonneg_left hs m0
      nlinarith only [smallEdge G x hx S c, sm', sq, hε, mul_nonneg cf (sq_nonneg (icoMass x S))]
    · have hA : icoMass x (S.filter (G.Adj v)) ≤ 1 := (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun i _ _ => hx i).trans hs
      obtain ⟨c,hh⟩ := ih G x hx _ hA hl
      obtain ⟨d,h⟩ := icoFurediSplit hr G x hx S v c (ε/2) (ε/4) hs hh (hd.trans H)
      refine ⟨d,?_⟩; push_cast; linarith
