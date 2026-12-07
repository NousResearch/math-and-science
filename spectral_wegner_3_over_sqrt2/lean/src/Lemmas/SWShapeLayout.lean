import Lemmas.SWShapeFrameEdges

theorem swShapeLayout {n L : ℕ} (G : SimpleGraph (Fin n)) (hL : 3 ≤ L) (c : (SimpleGraph.cycleGraph L).Copy G) (hInd : ∀ i j, G.Adj (c i) (c j) ↔ (SimpleGraph.cycleGraph L).Adj i j) (hc : G.Connected) (hs : SpectralWegner3Sqrt2.SpectralRadiusLe G (3 / Real.sqrt 2)) : ∃ (h : Fin L → ℕ) (e : Fin n ≃ (Σ i : Fin L, Fin (h i + 1))), ∀ u v, G.Adj u v ↔ (if (e u).1 = (e v).1 then Nat.dist (e u).2.val (e v).2.val else (e u).2.val + (e v).2.val + swCirc L (e u).1.val (e v).1.val) = 1 := by
  obtain ⟨h,F,onto⟩ := swShapeSpanningFramePositive G (by omega) c hc (swShapeNoFork G hL c hs)
  let e := Equiv.ofBijective F.emb ⟨F.emb.injective,onto⟩
  refine ⟨h,e.symm,fun u v => ?_⟩
  have t := swShapeFrameEdges G hL c hInd (swShapeThin G hs) F (e.symm u) (e.symm v)
  have tu : F.emb (e.symm u)=u := e.apply_symm_apply u
  have tv : F.emb (e.symm v)=v := e.apply_symm_apply v
  rwa [tu,tv] at t
