import Lemmas.SWBase
open SimpleGraph SpectralWegner3Sqrt2
open scoped Classical
private theorem pullRay {n m : ℕ} (G : SimpleGraph (Fin n)) (r : ℝ) (hs : SpectralRadiusLe G r) (f : Fin m ↪ Fin n) : SpectralRadiusLe (G.comap f) r := by
  classical
  intro x
  let ext : Fin n → ℝ := Function.extend f x (fun _ => 0)
  have hf i : ext (f i) = x i := f.injective.extend_apply _ _ _
  have hzero (j : Fin n) (hj : j ∉ Finset.univ.image f) : ext j = 0 := by
    change Function.extend f x _ j = _
    rw [Function.extend_apply']
    simpa using hj
  have sumf (g : Fin n → ℝ) (hg : ∀ j ∉ Finset.univ.image f, g j = 0) : ∑ i, g (f i) = ∑ j, g j := by
    calc
      _ = ∑ j ∈ Finset.univ.image f, g j := (Finset.sum_image (fun _ _ _ _ e => f.injective e)).symm
      _ = _ := Finset.sum_subset (Finset.subset_univ _) (fun j _ hj => hg j hj)
  have hnum := sumf (fun u => ∑ v : Fin n, if G.Adj u v then ext u * ext v else 0) (by intro j hj; simp [hzero j hj])
  have hden := sumf (fun u => (ext u)^2) (by intro j hj; simp [hzero j hj])
  have hrow (u : Fin m) : (∑ v : Fin m, if G.Adj (f u) (f v) then ext (f u)*ext (f v) else 0) = ∑ v : Fin n, if G.Adj (f u) v then ext (f u)*ext v else 0 := sumf (fun v => if G.Adj (f u) v then ext (f u)*ext v else 0) (by intro j hj; simp [hzero j hj])
  have hquot := hs ext
  rw [← hnum, ← hden] at hquot
  simp only [← hrow] at hquot
  simpa only [hf, SimpleGraph.comap_adj] using hquot
private theorem compWin {n k : ℕ} (G : SimpleGraph (Fin n)) (r : ℝ) (hs : SpectralRadiusLe G r) (hconn : ∀ (m : ℕ) (H : SimpleGraph (Fin m)), H.Connected → SpectralRadiusLe H r → swWin H k r) (C : G.ConnectedComponent) : ∃ c, swAdmits k r c ∧ ∃ f : C → Fin c, ∀ u v : C, (graphPower G k).Adj u.val v.val → f u ≠ f v := by
  classical
  let _ : Fintype C := Fintype.ofFinite _
  let F := Fintype.equivFin C
  let A := C.toSimpleGraph.comap F.symm
  let iso := SimpleGraph.Iso.comap F.symm C.toSimpleGraph
  have hA : A.Connected := iso.connected_iff.mpr C.connected_toSimpleGraph
  let emb : Fin (Fintype.card C) ↪ Fin n := F.symm.toEmbedding.trans (Function.Embedding.subtype _)
  have hrA : SpectralRadiusLe A r := pullRay G r hs emb
  obtain ⟨m,H,D,hH,hD,f,hf⟩ := hconn _ A hA hrA
  refine ⟨D.card, ⟨m,H,D,hH,hD,le_rfl⟩,fun u => f (F u), ?_⟩
  intro u v huv
  apply hf
  refine ⟨fun h => huv.1 (congrArg Subtype.val (F.injective h)), hA.preconnected _ _, ?_⟩
  obtain ⟨w, hw⟩ := huv.2.1.exists_walk_length_eq_dist
  have mem (x : Fin n) (hx : x ∈ w.support) : x ∈ C.supp := (C.mem_supp_iff x).mpr ((ConnectedComponent.sound (w.takeUntil x hx).reachable).symm.trans ((C.mem_supp_iff _).mp u.property))
  let wi := w.induce C.supp mem
  have hwlen : wi.length = w.length := (Walk.length_map (Embedding.induce C.supp).toHom wi).symm.trans (congrArg (fun (p : G.Walk u.val v.val) => p.length) (w.map_induce mem))
  let wz := wi.map iso.symm.toHom
  have hlen : wz.length = wi.length := Walk.length_map _ _
  exact (A.dist_le wz).trans ((hlen.trans (hwlen.trans hw)).le.trans huv.2.2)
theorem swComponents (k : ℕ) (r : ℝ) (hconn : ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.Connected → SpectralRadiusLe G r → swWin G k r) (n : ℕ) (G : SimpleGraph (Fin n)) (hs : SpectralRadiusLe G r) : swWin G k r := by
  classical
  cases n with
  | zero => exact ⟨0,G,∅,hs,by simp [IsCliqueIn],Fin.elim0,fun u => Fin.elim0 u⟩
  | succ n =>
    let _ : Fintype G.ConnectedComponent := Fintype.ofFinite _
    choose c hw f hf using compWin G r hs hconn
    obtain ⟨C,_,hmax⟩ := Finset.univ.exists_max_image c ⟨G.connectedComponentMk 0, Finset.mem_univ _⟩
    obtain ⟨m,H,D,hH,hD,hbound⟩ := hw C
    have bound (X : G.ConnectedComponent) : c X ≤ D.card := (hmax X (Finset.mem_univ _)).trans hbound
    let paint (X : G.ConnectedComponent) (u : X) := (f X u).castLE (bound X)
    let color (u : Fin (n+1)) := paint (G.connectedComponentMk u) ⟨u,rfl⟩
    have coinc (X : G.ConnectedComponent) (u : Fin (n+1)) (h : G.connectedComponentMk u = X) : color u = paint X ⟨u,h⟩ := by cases h; rfl
    refine ⟨m,H,D,hH,hD,color,?_⟩
    intro u v edge he
    let X := G.connectedComponentMk u
    have xv : G.connectedComponentMk v = X := (ConnectedComponent.sound edge.2.1).symm
    have hcol : paint X ⟨u,rfl⟩ = paint X ⟨v,xv⟩ := (coinc X u rfl).symm.trans (he.trans (coinc X v xv))
    exact hf X _ _ edge (Fin.castLE_injective (bound X) hcol)
