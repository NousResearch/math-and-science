import Lemmas.SWShapeForkTechnical
open SimpleGraph SWShapeArm
open scoped Classical

theorem swShapeCycleSeed {n L : ℕ} (G : SimpleGraph (Fin n)) (hL : 3 ≤ L) (c : (cycleGraph L).Copy G) (o : Fin L) : ∃ x : Fin n → ℝ, Ticket G x (c o) ∧ ∀ v, v ∉ Set.range c → x v = 0 := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hL
  rw [Nat.add_comm] at hk; subst L
  let C := cycleGraph (k+3)
  have conn : C.Connected := connected_cycleGraph_add_one
  let d (i : Fin (k+3)) := C.dist i o
  let z (i : Fin (k+3)) := q^(d i)
  let x : Fin n → ℝ := Function.extend c z (fun _ => 0)
  have atc (i : Fin (k+3)) : x (c i)=z i := c.injective.extend_apply _ _ _
  have off (v) (hv : v ∉ Set.range c) : x v=0 := Function.extend_apply' _ _ _ hv
  obtain ⟨qp,ql,qs,_⟩ := facts
  have pz (i) : 0<z i := pow_pos qp _
  have nn (v) : 0≤x v := by
    by_cases h : v ∈ Set.range c
    · obtain ⟨i,rfl⟩ := h; rw [atc]; exact (pz i).le
    · rw [off _ h]
  have step {i j} (e : C.Adj i j) : d j ≤ d i+1 := by
    have H := e.symm.reachable.dist_triangle_left o
    have E := C.dist_le (.cons e.symm .nil)
    dsimp [d]; simp at E; omega
  have lower {i j} (e : C.Adj i j) : q*z i ≤ z j := by simpa [z,pow_succ,mul_comm] using pow_le_pow_of_le_one qp.le ql.le (step e)
  have pred (i) (hi : i≠o) : ∃ j, C.Adj i j ∧ d i=d j+1 := by
    obtain ⟨w,hw⟩ := (conn.preconnected i o).exists_walk_length_eq_dist
    have hlen : 0<w.length := by have := (conn.preconnected i o).dist_eq_zero_iff; omega
    let j := w.getVert 1
    have adj : C.Adj i j := by simpa [j] using w.adj_getVert_succ (i:=0) hlen
    have E := C.dist_le (w.drop 1)
    rw [Walk.drop_length] at E
    have T := step adj.symm
    exact ⟨j,adj,by change C.dist i o = C.dist (w.getVert 1) o + 1; dsimp [d,j] at T; omega⟩
  have pair {i a b : Fin (k+3)} (ea : C.Adj i a) (eb : C.Adj i b) (ne : a≠b) : z a+z b ≤ row G x (c i) := by
    let t (j : Fin n) := if G.Adj (c i) j then x j else 0
    have nt (j) : 0≤t j := by dsimp [t]; split <;> simp [nn]
    have gea : G.Adj (c i) (c a) := c.toHom.map_rel' ea
    have geb : G.Adj (c i) (c b) := c.toHom.map_rel' eb
    calc
      _ = t (c a) + t (c b) := by dsimp [t]; rw [ite_eq_left gea,ite_eq_left geb,atc,atc]
      _ = ∑ j ∈ {c a,c b}, t j := (Finset.sum_pair (f:=t) (fun h => ne (c.injective h))).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ => nt j)
  have two (i : Fin (k+3)) : 1 < (C.neighborFinset i).card := by rw [C.card_neighborFinset_eq_degree]; change 1 < (cycleGraph (k+3)).degree i; rw [cycleGraph_degree_three_le]; decide
  refine ⟨x, ⟨nn,by rw [atc]; exact pz _,?_,?_⟩,off⟩
  · intro v hv
    by_cases H : v ∈ Set.range c
    · obtain ⟨i,rfl⟩ := H
      obtain ⟨a,ea,da⟩ := pred i (fun eq => hv (congrArg c eq))
      obtain ⟨b,hb,hne⟩ := Finset.exists_mem_ne (two i) a
      have eb := (C.mem_neighborFinset i b).mp hb
      have za : z i = z a*q := by dsimp [z]; rw [da,pow_succ]
      have eq : R*z i = z a+q*z i := by rw [za]; dsimp [R]; nlinarith only [congrArg (fun t : ℝ => t*z a) qs]
      rw [atc,eq]; linarith only [pair ea eb hne.symm,lower eb]
    · rw [off _ H,mul_zero]; exact Finset.sum_nonneg fun j _ => by split <;> simp [nn]
  · obtain ⟨a,ha,b,hb,ne⟩ := Finset.one_lt_card.mp (two o)
    have ea := (C.mem_neighborFinset o a).mp ha
    have eb := (C.mem_neighborFinset o b).mp hb
    rw [atc]; linarith only [pair ea eb ne,lower ea,lower eb]
