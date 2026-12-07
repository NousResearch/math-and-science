import Lemmas.IcoBase
open scoped Classical
noncomputable section

def icoRewire {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) (S : Finset (Fin n)) (h : v ∉ S) : SimpleGraph (Fin n) where
  Adj i j := if i = v then j ∈ S else if j = v then i ∈ S else G.Adj i j
  symm := ⟨by intro i j; by_cases a : i = v <;> by_cases b : j = v <;> simp [a,b,G.adj_comm i j]⟩
  loopless := ⟨by intro i; by_cases a : i = v <;> simp [a,h]⟩

theorem icoGoodNeighborSwitch {n d : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) (A S : Finset (Fin n)) (hv : v ∉ S) (hf : icoFree G) (hA : 12*d+12 < A.card) (hS : ∀ w ∈ S, (A.filter (fun u => ¬G.Adj w u)).card ≤ d) : icoFree (icoRewire G v S hv) := by
  rintro ⟨f,inj,edge⟩
  let bad (j : Fin 12) := if f j ∈ S then A.filter (fun u => ¬G.Adj (f j) u) else ∅
  let used := Finset.univ.image f
  let B := Finset.univ.biUnion bad
  have badsmall (j : Fin 12) : (bad j).card ≤ d := by by_cases h : f j ∈ S; simpa [bad,h] using hS _ h; simp [bad,h]
  have bsmall : B.card ≤ 12*d := by simpa [B] using Finset.card_biUnion_le_card_mul Finset.univ bad d (fun j _ => badsmall j)
  have usmall : used.card ≤ 12 := by simpa [used] using Finset.card_image_le (s:=Finset.univ) (f:=f)
  have ex : ¬ A ⊆ B ∪ used := by intro hh; have := Finset.card_le_card hh; have := Finset.card_union_le B used; omega
  obtain ⟨u,hu,avoid⟩ := Finset.not_subset.mp ex
  have unused (j : Fin 12) : u ≠ f j := by intro eq; apply avoid; exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,eq.symm⟩)
  have good (j : Fin 12) (hj : f j ∈ S) : G.Adj (f j) u := by
    by_contra ng; apply avoid; apply Finset.mem_union_left; apply Finset.mem_biUnion.mpr; exact ⟨j,Finset.mem_univ _,by simp [bad,hj,hu,ng]⟩
  apply hf; refine ⟨fun i => if f i = v then u else f i, ?_, ?_⟩
  · intro i j eq; by_cases a : f i = v <;> by_cases b : f j = v <;> simp [a,b,unused,Ne.symm (unused _)] at eq <;> exact inj (by first | exact a.trans b.symm | exact eq)
  · intro i j hij; have e := edge i j hij; change (if f i = v then f j ∈ S else if f j = v then f i ∈ S else G.Adj (f i) (f j)) at e
    by_cases a : f i = v <;> by_cases b : f j = v <;> simp only [a,b,ite_true,ite_false] at e ⊢
    · exact (hv e).elim
    · exact (good j e).symm
    · exact good i e
    · exact e
