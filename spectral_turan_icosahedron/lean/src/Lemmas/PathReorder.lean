import Lemmas.IcoBase
set_option maxRecDepth 100000
set_option maxHeartbeats 1500000
private def flipAt {t : ℕ} (j : Fin t) (s : Fin (t+1)) : Fin (t+1) := ⟨if s.val ≤ j.val then s.val else t+(j.val+1)-s.val, by split <;> omega⟩
private def rotAt {t : ℕ} (j : Fin t) (i s : Fin (t+1)) : Fin (t+1) := flipAt j ((flipAt j i) + s)
private def allowed {t : ℕ} (j : Fin t) (x y : Fin (t+1)) : Prop := x.val+1=y.val ∨ y.val+1=x.val ∨ (x=j.castSucc ∧ y=Fin.last t) ∨ (y=j.castSucc ∧ x=Fin.last t) ∨ (x=0 ∧ y=j.succ) ∨ (y=0 ∧ x=j.succ)
private instance {t : ℕ} (j : Fin t) (x y : Fin (t+1)) : Decidable (allowed j x y) := by unfold allowed; infer_instance
private theorem cycleCert : ∀ (m : Fin 5) (j : Fin m.val) (i : Fin (m.val+1)), rotAt j i 0 = i ∧ (∀ x y, rotAt j i x = rotAt j i y → x=y) ∧ (∀ k : Fin m.val, allowed j (rotAt j i k.castSucc) (rotAt j i k.succ)) := by decide +kernel
theorem icoShortRotate {n t : ℕ} (ht : t < 5) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (p : Fin (t+1) ↪ Fin n) (hp : ∀ j : Fin t, G.Adj (p j.castSucc) (p j.succ)) (h₁ : 3 ≤ (Finset.univ.filter (fun j : Fin t => G.Adj (p 0) (p j.succ))).card) (h₂ : 3 ≤ (Finset.univ.filter (fun j : Fin t => G.Adj (p (Fin.last t)) (p j.castSucc))).card) (i : Fin (t+1)) : ∃ q : Fin (t+1) ↪ Fin n, q 0 = p i ∧ (∀ k, ∃ l, q k = p l) ∧ ∀ j : Fin t, G.Adj (q j.castSucc) (q j.succ) := by
  let A := Finset.univ.filter (fun j : Fin t => G.Adj (p 0) (p j.succ))
  let B := Finset.univ.filter (fun j : Fin t => G.Adj (p (Fin.last t)) (p j.castSucc))
  have he := Finset.card_inter_add_card_union A B
  have hu : (A ∪ B).card ≤ t := by simpa using (A ∪ B).card_le_univ
  have ha : 3 ≤ A.card := h₁
  have hb : 3 ≤ B.card := h₂
  obtain ⟨j,hj⟩ := Finset.card_pos.mp (show 0 < (A ∩ B).card by omega)
  obtain ⟨hjA,hjB⟩ := Finset.mem_inter.mp hj
  have hA := (Finset.mem_filter.mp hjA).2
  have hB := (Finset.mem_filter.mp hjB).2
  obtain ⟨hz, hin, hed⟩ := cycleCert ⟨t,ht⟩ j i
  let q : Fin (t+1) ↪ Fin n := ⟨p ∘ rotAt j i, p.injective.comp hin⟩
  refine ⟨q, congrArg p hz, fun k => ⟨_, rfl⟩, ?_⟩
  have next {x y : Fin (t+1)} (hh : x.val+1 = y.val) : G.Adj (p x) (p y) := by
    let k : Fin t := ⟨x.val, by omega⟩
    have ex : k.castSucc = x := Fin.ext rfl
    have ey : k.succ = y := Fin.ext hh
    simpa [ex,ey] using hp k
  intro k
  change G.Adj (p _) (p _)
  rcases hed k with hh | hh | ⟨hx,hy⟩ | ⟨hx,hy⟩ | ⟨hx,hy⟩ | ⟨hx,hy⟩
  · exact next hh
  · exact (next hh).symm
  · rw [hx,hy]; exact hB.symm
  · rw [hx,hy]; exact hB
  · rw [hx,hy]; exact hA
  · rw [hx,hy]; exact hA.symm
