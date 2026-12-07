import Lemmas.PathSix
open scoped Classical
private def edgeSum {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (A B : Finset (Fin n)) : ℕ := ∑ x ∈ A, (B.filter (G.Adj x)).card
private theorem swapSum {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (A B : Finset (Fin n)) : edgeSum G A B = edgeSum G B A := by
  unfold edgeSum
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => if_congr (G.adj_comm w v) rfl rfl
private theorem addSum {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (A B C : Finset (Fin n)) (h : Disjoint A B) : edgeSum G (A ∪ B) C = edgeSum G A C + edgeSum G B C := Finset.sum_union h

theorem icoGoodMaskEdges {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (A S : Finset (Fin n)) (dis : Disjoint A S) (h : ¬ ∃ p : Fin 6 ↪ Fin n, (∀ i, p i ∈ A ∪ S) ∧ ∀ j : Fin 5, G.Adj (p j.castSucc) (p j.succ)) : (∑ v ∈ A, (A.filter (G.Adj v)).card) + 2*(∑ v ∈ S, (A.filter (G.Adj v)).card) ≤ 4*(A.card+S.card) := by
  let T := A ∪ S
  let H : SimpleGraph (Fin n) := {Adj := fun x y => x ∈ T ∧ y ∈ T ∧ G.Adj x y, symm := ⟨fun _ _ h => ⟨h.2.1,h.1,h.2.2.symm⟩⟩, loopless := ⟨fun _ h => h.2.2.ne rfl⟩}
  have nh : ¬ ∃ f : Fin 6 ↪ Fin n, ∀ j : Fin 5, H.Adj (f j.castSucc) (f j.succ) := by
    rintro ⟨p,hp⟩
    refine h ⟨p,?_,fun j => (hp j).2.2⟩
    intro i
    rcases i.eq_castSucc_or_eq_last with ⟨j,rfl⟩ | rfl
    · exact (hp j).1
    · exact (hp 4).2.1
  have deg : edgeSum G T T ≤ 4*T.card := by
    have bound := icoPathSixDegreeBound H nh T
    have eq (x) (hx : x ∈ T) : T.filter (H.Adj x) = T.filter (G.Adj x) := by ext v; simp [H,hx]
    simpa only [edgeSum, Finset.sum_congr rfl (fun x hx => congrArg Finset.card (eq x hx))] using bound
  change edgeSum G A A + 2*edgeSum G S A ≤ _
  unfold T at deg
  rw [addSum G A S _ dis,swapSum G A (A ∪ S), addSum G A S _ dis,swapSum G S (A ∪ S),addSum G A S _ dis, swapSum G A S, Finset.card_union_of_disjoint dis] at deg
  omega
