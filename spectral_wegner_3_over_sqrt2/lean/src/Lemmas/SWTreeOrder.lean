import Lemmas.SWBase
open SimpleGraph SpectralWegner3Sqrt2
private theorem geod {V : Type} {G : SimpleGraph V} (ha : G.IsAcyclic) {a b : V} (P : G.Walk a b) (hp : P.IsPath) : P.length = G.dist a b := by
  obtain ⟨Q,hQ⟩ := P.reachable.exists_walk_length_eq_dist
  haveI := ha.subsingleton_path a b
  have eq := Subsingleton.elim (⟨P,hp⟩ : G.Path a b) ⟨Q,Q.isPath_of_length_eq_dist hQ⟩
  exact (congrArg (fun p : G.Path a b => p.val.length) eq).trans hQ
private theorem firstHit {V : Type} {G : SimpleGraph V} (ha : G.IsAcyclic) {v o : V} (P : G.Walk v o) (hp : P.IsPath) {x : V} (Q : G.Walk x o) (hq : Q.IsPath) : ∃ a : ℕ, a ≤ P.length ∧ G.dist x o = G.dist x (P.getVert a) + (P.length-a) ∧ G.dist v x = a + G.dist x (P.getVert a) := by
  classical
  let S := P.support.toFinset
  have hn : (S.filter (fun t => t ∈ Q.support)).Nonempty := ⟨o,Finset.mem_filter.mpr ⟨by simp [S], Q.end_mem_support⟩⟩
  obtain ⟨w, hwS, hwQ, hem⟩ := Q.exists_mem_support_mem_erase_mem_support_takeUntil_eq_empty S hn
  have hwP : w ∈ P.support := by simpa [S] using hwS
  obtain ⟨a,ea,ha'⟩ := Walk.mem_support_iff_exists_getVert.mp hwP
  subst w
  let R := Q.takeUntil (P.getVert a) hwQ
  have hR : R.IsPath := hq.takeUntil hwQ
  have hit {t : V} (h1 : t ∈ R.support) (h2 : t ∈ P.support) : t = P.getVert a := by
    by_contra hn
    have H : t ∈ (S.erase (P.getVert a)).filter (fun t => t ∈ R.support) := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hn,by simpa [S] using h2⟩,h1⟩
    rw [hem] at H
    exact Finset.notMem_empty _ H
  have join {y : V} (Z : G.Walk (P.getVert a) y) (hZ : Z.IsPath) (hsub : Z.support ⊆ P.support) : G.dist x y = R.length + Z.length := by
    have hnod := hZ.support_nodup
    rw [← Z.cons_tail_support] at hnod
    have hnmem := (List.nodup_cons.mp hnod).1
    have happ : (R.append Z).IsPath := (Walk.isPath_append _ _).mpr ⟨hR,hZ.tail,fun {t} hr ht => hnmem (hit hr (hsub (List.mem_of_mem_tail ht)) ▸ ht)⟩
    exact (geod ha _ happ).symm.trans (Walk.length_append _ _)
  have subTake : (P.take a).reverse.support ⊆ P.support := by rw [Walk.support_reverse, Walk.support_take]; intro t ht; exact List.mem_of_mem_take (by simpa using ht)
  have subDrop : (P.drop a).support ⊆ P.support := by
    intro t ht
    obtain ⟨b,he,-⟩ := Walk.mem_support_iff_exists_getVert.mp ht
    rw [Walk.drop_getVert] at he
    exact he ▸ P.getVert_mem_support _
  have one := join (P.take a).reverse (hp.take a).reverse subTake
  have two := join (P.drop a) (hp.drop a) subDrop
  rw [Walk.length_reverse,Walk.take_length,min_eq_left ha',geod ha _ hR] at one
  rw [Walk.drop_length,geod ha _ hR] at two
  exact ⟨a,ha',two,by rw [G.dist_comm]; omega⟩
theorem swTreeOrder {n k : ℕ} (G : SimpleGraph (Fin n)) (ht : G.IsTree) : ∃ d, swLater (graphPower G k) ∅ d := by
  let o := Classical.choice ht.connected.nonempty
  refine ⟨fun x => G.dist x o,?_⟩
  intro v _ x y hx hy dx dy hxy
  simp only [Finset.notMem_empty, false_or] at dx dy
  obtain ⟨P,hP⟩ := (ht.connected.preconnected v o).exists_walk_length_eq_dist
  have hpath := P.isPath_of_length_eq_dist hP
  have proj (z : Fin n) : ∃ a, a ≤ P.length ∧ G.dist z o = G.dist z (P.getVert a) + (P.length-a) ∧ G.dist v z = a + G.dist z (P.getVert a) := by
    obtain ⟨Q,hQ⟩ := (ht.connected.preconnected z o).exists_walk_length_eq_dist
    exact firstHit ht.isAcyclic P hpath Q (Q.isPath_of_length_eq_dist hQ)
  obtain ⟨a,ha,xa,va⟩ := proj x
  obtain ⟨b,hb,yb,vb⟩ := proj y
  have via (a b : ℕ) (hab : a ≤ b) (hb : b ≤ P.length) : G.dist (P.getVert a) (P.getVert b) ≤ b-a := by
    let Z := (P.drop a).take (b-a)
    have he : (P.drop a).getVert (b-a) = P.getVert b := by rw [Walk.drop_getVert]; congr 1; omega
    have hlen : Z.length ≤ b-a := by dsimp [Z]; rw [Walk.take_length]; exact min_le_left _ _
    have H := (G.dist_le Z).trans hlen
    rwa [he] at H
  have tri (x y : Fin n) (a b : ℕ) (hab : a ≤ b) (hb : b ≤ P.length) : G.dist x y ≤ G.dist x (P.getVert a) + (b-a) + G.dist y (P.getVert b) := by
    have t1 := (ht.connected.preconnected x (P.getVert a)).dist_triangle_left y
    have t2 := (ht.connected.preconnected (P.getVert a) (P.getVert b)).dist_triangle_left y
    rw [show G.dist (P.getVert b) y = G.dist y (P.getVert b) from SimpleGraph.dist_comm] at t2
    have t3 := via a b hab hb
    omega
  refine ⟨hxy,ht.connected.preconnected _ _,?_⟩
  have hvx := hx.2.2
  have hvy := hy.2.2
  rcases le_total a b with hab|hba
  · have := tri x y a b hab hb; omega
  · have := tri y x b a hba ha; rw [SimpleGraph.dist_comm (u:=x) (v:=y)]; omega
