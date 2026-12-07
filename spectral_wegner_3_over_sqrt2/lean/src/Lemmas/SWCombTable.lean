import Lemmas.SWCombGraph
namespace SWComb
noncomputable def ratio (v : List ℕ) (g t : ℕ) : ℝ := let k := min t (g-1); ((v[min k (g-k)]?.getD 0 : ℕ):ℝ) / ((v[min (k+1) (g-(k+1))]?.getD 0:ℕ):ℝ)
noncomputable def branchRatio (v : List ℕ) (t : ℕ) : ℝ := ((v[t+1]?.getD 0:ℕ):ℝ) / ((v[t]?.getD 0:ℕ):ℝ)
private theorem flat (v : List ℕ) (g t : ℕ) (h : g-1 ≤ t) : ratio v g t = ratio v g (g-1) := by simp [ratio,min_eq_right h]
private theorem fill {g a B : ℕ} (v l : List ℕ) (c1 : ∀ t < g, 0 < ratio v g t) (c2 : ∀ t < a, 0 < branchRatio l t) (c3 : 1/ratio v g 0+ratio v g (g-1)+branchRatio l 0 ≤ swZ B) (c4 : ∀ t ≤ g, 0<t → 1/ratio v g t+ratio v g (t-1) ≤ swZ B) (c5 : ∀ t < a, 1/branchRatio l t+(if t+1<a then branchRatio l (t+1) else 0) ≤ swZ B) (hg : 0<g) : ∃ A K : ℕ → ℝ, (∀ t, 0<A t) ∧ (∀ t, t<a → 0<K t) ∧ (∀ t, g-1≤t → A t = A (g-1)) ∧ (1/A 0+A (g-1)+K 0 ≤ swZ B) ∧ (∀ t, 0<t → 1/A t+A (t-1) ≤ swZ B) ∧ (∀ t, t<a → 1/K t+(if t+1<a then K (t+1) else 0) ≤ swZ B) := by
  refine ⟨ratio v g,branchRatio l,?_,c2,flat _ _,c3,?_,c5⟩
  · intro t; by_cases h : t<g
    · exact c1 t h
    · rw [flat _ _ _ (by omega)]; exact c1 _ (by omega)
  · intro t ht; by_cases h : t≤g
    · exact c4 t h ht
    · rw [flat v g t (by omega),flat v g (t-1) (by omega)]; simpa only [flat v g g (by omega)] using c4 g le_rfl hg
set_option maxHeartbeats 900000 in
theorem table {B a g : ℕ} (he : (a,g) ∈ swPairs B) : ∃ A K : ℕ → ℝ, (∀ t, 0<A t) ∧ (∀ t, t<a → 0<K t) ∧ (∀ t, g-1≤t → A t = A (g-1)) ∧ (1/A 0+A (g-1)+K 0 ≤ swZ B) ∧ (∀ t, 0<t → 1/A t+A (t-1) ≤ swZ B) ∧ (∀ t, t<a → 1/K t+(if t+1<a then K (t+1) else 0) ≤ swZ B) := by
  have BB : B=2 ∨ B=3 ∨ B=4 := by by_contra! h; simp [swPairs,h.1,h.2.1,h.2.2] at he
  rcases BB with rfl|rfl|rfl
  · obtain ⟨rfl,rfl⟩ : a=1 ∧ g=7 := by simpa [swPairs] using he
    apply fill [1000000,805263,684610,626941] [1000000,478015] <;> first | (intro t h; interval_cases t <;> norm_num [ratio,branchRatio,swZ]) | norm_num [ratio,branchRatio,swZ]
  · obtain ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ : (a=1 ∧ g=6) ∨ (a=2 ∧ g=10) := by simpa [swPairs] using he
    · apply fill [1000000,804600,695131,659901] [1000000,474657] <;> first | (intro t h; interval_cases t <;> norm_num [ratio,branchRatio,swZ]) | norm_num [ratio,branchRatio,swZ]
    · apply fill [1000000,746903,573575,461504,398721,378521] [1000000,612694,290823] <;> first | (intro t h; interval_cases t <;> norm_num [ratio,branchRatio,swZ]) | norm_num [ratio,branchRatio,swZ]
  · obtain ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ : (a=1 ∧ g=5) ∨ (a=2 ∧ g=9) := by simpa [swPairs] using he
    · apply fill [1000000,820931,736269] [1000000,472817] <;> first | (intro t h; interval_cases t <;> norm_num [ratio,branchRatio,swZ]) | norm_num [ratio,branchRatio,swZ]
    · apply fill [1000000,745026,575729,472640,423904] [1000000,608948,287925] <;> first | (intro t h; interval_cases t <;> norm_num [ratio,branchRatio,swZ]) | norm_num [ratio,branchRatio,swZ]
end SWComb
