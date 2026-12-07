import Lemmas.SWBase

theorem swDeepOrder {n L k : ℕ} {G : SimpleGraph (Fin n)} {h : Fin L → ℕ} (M : SWModel G L h) : swLater (SpectralWegner3Sqrt2.graphPower G k) (swKeep M k) (fun v => (M.coord v).2.val) := by
  classical
  let s (a : Fin n) := (M.coord a).1
  let d (a : Fin n) := (M.coord a).2.val
  have formula (a c : Fin n) : G.dist a c = if s a = s c then Nat.dist (d a) (d c) else d a + d c + swCirc L (s a).val (s c).val := M.dist a c
  have keep (a : Fin n) : a ∈ swKeep M k ↔ 2 * d a < k := by simp [swKeep, d]
  intro v hv x y hvx hvy hx hy hxy
  have deep : k ≤ 2 * d v := Nat.le_of_not_gt (fun e => hv ((keep v).2 e))
  have later (a : Fin n) (ha : a ∈ swKeep M k ∨ d a ≤ d v) : d a ≤ d v := by
    rcases ha with ha | ha
    · have := (keep a).1 ha
      omega
    · exact ha
  have dx := later x hx
  have dy := later y hy
  have vx : G.dist v x ≤ k := hvx.2.2
  have vy : G.dist v y ≤ k := hvy.2.2
  refine ⟨hxy, M.reach x y, ?_⟩
  have same (a c : Fin n) (ha : s a = s v) (da : d a ≤ d v) (dc : d c ≤ d v)
      (hva : G.dist v a ≤ k) (hvc : G.dist v c ≤ k) : G.dist a c ≤ k := by
    by_cases hc : s v = s c
    · rw [formula, ite_eq_left (ha.trans hc)]
      rw [formula, ite_eq_left ha.symm] at hva
      rw [formula, ite_eq_left hc] at hvc
      simp only [Nat.dist] at hva hvc ⊢
      omega
    · rw [formula, ite_eq_right (fun e => hc (ha.symm.trans e)), ha]
      rw [formula, ite_eq_right hc] at hvc
      omega
  by_cases hxs : s x = s v
  · exact same x y hxs dx dy vx vy
  by_cases hys : s y = s v
  · rw [SimpleGraph.dist_comm (u := x) (v := y)]
    exact same y x hys dy dx vy vx
  let base : (Σ i : Fin L, Fin (h i + 1)) := ⟨s v, ⟨0, Nat.zero_lt_succ _⟩⟩
  let b := M.coord.symm base
  have sb : s b = s v := by
    change (M.coord b).1 = base.1
    rw [show M.coord b = base from M.coord.apply_symm_apply base]
  have db : d b = 0 := congrArg (fun a : Σ i : Fin L, Fin (h i + 1) => a.2.val) (M.coord.apply_symm_apply base)
  have via (z : Fin n) (hz : s z ≠ s v) : G.dist b z + d v = G.dist v z := by
    simp only [formula, sb, db, ite_eq_right (Ne.symm hz), Nat.zero_add]
    omega
  have tx := via x hxs
  have ty := via y hys
  have tri := (M.reach x b).dist_triangle_left y
  rw [show G.dist x b = G.dist b x from SimpleGraph.dist_comm] at tri
  omega
