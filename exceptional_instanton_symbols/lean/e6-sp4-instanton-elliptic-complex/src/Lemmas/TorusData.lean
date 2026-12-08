import Lemmas.Split
namespace E6Sp4InstantonComplex
private def qOdd (s : List ℕ) : ℤ := ((s.filter (fun a => a%2=1)).length : ℤ)
private def qWeight (i : Fin 42) : ℤ := qOdd ((sCol i).headD ([],0)).1
private def qPair (g : Fin 36) := symPairs.getD g.val (0,0)
private def qActs (g : Fin 36) : List (ℕ × ℕ × ℤ) := let (a,b) := qPair g; if a=b then [symAct a b] else [symAct a b,symAct b a]
private def qD (g : Fin 36) : ℤ := 3 + ((qPair g).1%2 : ℕ) + ((qPair g).2%2 : ℕ)
private theorem qComp : ∀ i : Fin 42, ∀ p ∈ sCol i, qOdd (compList p.1) = 4 - qWeight i := by decide +kernel
set_option maxHeartbeats 6000000 in
private theorem qActWeight (g : Fin 36) : ∀ j : Fin 42, ∀ p ∈ sCol j, ∀ u ∈ qActs g,
    (replaceElem u.1 u.2.1 p.1).all (fun t => qOdd t.1 == 4 + qWeight j - qD g) = true := by fin_cases g <;> decide +kernel
private theorem qEntry (g : Fin 36) (i j : Fin 42) : splitEntry g i j = 0 ∨ qWeight i + qWeight j = qD g := by
  apply or_iff_not_imp_right.mpr
  intro hn
  unfold splitEntry
  apply List.sum_eq_zero
  intro x hx
  simp only [List.mem_flatMap, List.mem_map] at hx
  obtain ⟨⟨r,z⟩,hr,⟨s,h⟩,hs,⟨u,v,c⟩,hu,rfl⟩ := hx
  have hw := qActWeight g j (s,h) hs (u,v,c) hu
  have hc : qOdd (compList r) = 4 - qWeight i := qComp i (r,z) hr
  change (replaceElem u v s).all _ = true at hw
  cases he : replaceElem u v s with
  | none => rfl
  | some p =>
    obtain ⟨t,e⟩ := p
    by_cases htr : t = compList r
    · subst t
      simp [he] at hw
      omega
    · simp [htr]
theorem torus_weight_data : ∃ w : Fin 42 → ℤ, (w 0 = 0 ∧ ∀ i, i ≠ 0 → 0 < w i) ∧ ∀ g, ∃ d : ℤ, ∀ i j, splitEntry g i j = 0 ∨ w i + w j = d := by
  exact ⟨qWeight, by decide +kernel, fun g => ⟨qD g, qEntry g⟩⟩
end E6Sp4InstantonComplex
