import Lemmas.SWCombFees
import Lemmas.SWCombReduce
open SWComb SimpleGraph SpectralWegner3Sqrt2
open scoped Classical
private theorem pairValues {B a g : ℕ} (he : (a,g) ∈ swPairs B) : 2≤B ∧ (a=1 ∨ a=2) ∧ 2*a+1≤g := by
  have BB : B=2 ∨ B=3 ∨ B=4 := by by_contra! h; simp [swPairs,h.1,h.2.1,h.2.2] at he
  rcases BB with rfl|rfl|rfl <;> simp [swPairs] at he <;> omega

private theorem sums {N P a : ℕ} (f : Fin P ↪ Fin N) (d : Fin N → ℕ) (A K : ℕ → ℝ) (hN : 3≤N) (ha : a=1 ∨ a=2) (u : V N P a) : (∑ v, fee f d A K u v) = (match u with | .inl i => 1/A (d i)+A (d (nextSite i))+(if ∃ j, f j=i then K 0 else 0) | .inr (s,_) => 1/K s.val+(if s.val+1<a then K (s.val+1) else 0)) := by
  classical
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  cases u with
  | inl i =>
    have hb : (∑ j : Fin N, fee (a:=a) f d A K (.inl i) (.inl j)) = 1/A (d i)+A (d (nextSite i)) := by
      rw [Finset.sum_eq_add (prevSite i) (nextSite i) (steps hN i i).1.symm]
      · simp only [fee,ite_true,ite_eq_right (steps hN i i).1,ite_eq_left ((uniqueNext _ _).mpr rfl)]
      · intro j _ H; simp [fee,Ne.symm H.2,uniqueNext j i, H.1]
      · simp
      · simp
    rw [hb]; congr 1
    by_cases H : ∃ j, f j=i
    · obtain ⟨j,hj⟩ := H
      have eq (b : Fin P) : i=f b ↔ j=b := by rw [← hj]; exact f.injective.eq_iff
      rcases ha with rfl|rfl <;> simp [Fin.sum_univ_two,fee,eq,show ∃ b, f b=i from ⟨j,hj⟩]
    · have eq (b : Fin P) : i ≠ f b := fun e => H ⟨b,e.symm⟩
      simp [fee,H,eq]
  | inr s =>
    rcases s with ⟨s,j⟩; rcases ha with rfl|rfl <;> fin_cases s <;> simp [fee,Fin.sum_univ_two,Fin.isValue]

theorem swCombComparisonSpectral {N P B a g : ℕ} (he : (a,g) ∈ swPairs B) (f : Fin P ↪ Fin N) (hn : 3≤N) (hp : 1≤P) (hg : g≤N) (gap : ∀ i j, i ≠ j → g ≤ swCirc N (f i).val (f j).val) : SpectralRadiusLe (graph (a:=a) f) (swZ B) := by
  classical
  obtain ⟨d,dz,ds,dg⟩ := directional f hp hg gap
  obtain ⟨A,K,hA,hK,flat,root,step,leg⟩ := table he
  let e := label N P a
  let W (u v : Fin (N+a*P)) := fee f d A K (e.symm u) (e.symm v)
  have pr := feeProperties f d A K hA hK hn
  apply swEdgeBudget _ _ W
  · intro i j h; exact ((pr (e.symm i) (e.symm j)).1 h).1
  · intro i j h; exact ((pr (e.symm i) (e.symm j)).1 h).2
  · intro i
    calc
      _ = ∑ j : Fin (N+a*P), W i j := by apply Finset.sum_congr rfl; intro j _; split; rfl; next h => exact ((pr (e.symm i) (e.symm j)).2 h).symm
      _ = ∑ v : V N P a, fee f d A K (e.symm i) v := by rw [← e.sum_comp]; simp [W]
      _ ≤ swZ B := by
        rw [sums f d A K hn (pairValues he).2.1]; cases e.symm i with
        | inl v => by_cases H : d v=0
                   · simpa only [H,ite_eq_left ((dz v).mp H),flat _ (dg v H)] using root
                   · have no := mt (dz v).mpr H
                     simpa only [ite_eq_right no,add_zero,ds v H] using step (d v) (by omega)
        | inr s => exact leg s.1.val s.1.isLt

theorem swCombWitness {n L k : ℕ} {G : SimpleGraph (Fin n)} {h : Fin L → ℕ} (M : SWModel G L h) (hk : 1 ≤ k) (r : ℝ) (hs : SpectralWegner3Sqrt2.SpectralRadiusLe G r) (a g : ℕ) (he : (a,g) ∈ swPairs (swTier h)) : swAdmits k r (swPairCap k a g) := by
  obtain ⟨hb,_,hg⟩ := pairValues he
  exact swCombReduce r (swCombOriginalBudget M hs hb).le hg (swCombComparisonSpectral he)
