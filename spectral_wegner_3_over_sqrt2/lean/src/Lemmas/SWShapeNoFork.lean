import Lemmas.SWShapeCycleSeed
open SWShapeArm SimpleGraph
private theorem along {n : ℕ} {G : SimpleGraph (Fin n)} {u v : Fin n} (p : G.Walk u v) (hp : p.IsPath) (x : Fin n → ℝ) (hx : Ticket G x u) (hz : ∀ a ∈ p.support, a≠u → x a=0) : ∃ y : Fin n → ℝ, Ticket G y v ∧ ∀ a, a ∉ p.support → y a = x a := by
  induction p generalizing x with
  | nil => exact ⟨x,hx,fun _ _ => rfl⟩
  | @cons a b z e p ih =>
    obtain ⟨hpath,hn⟩ := (Walk.cons_isPath_iff e p).mp hp
    have hzb : x b=0 := hz b (by simp [p.start_mem_support]) e.ne.symm
    let x' := add x b (q*x a)
    have h' : Ticket G x' b := push hx e hzb
    have off (j) (hj : j ∈ p.support) (hne : j≠b) : x' j=0 := by
      have hj' : j≠a := fun eq => hn (eq ▸ hj)
      have h0 := hz j (by simp [hj]) hj'
      simp [x',add,hne,h0]
    obtain ⟨y,hy,hy'⟩ := ih hpath x' h' off
    refine ⟨y,hy,fun j hj => ?_⟩
    have hp' : j ∉ p.support := fun H => hj (List.mem_cons_of_mem _ H)
    have hjb : j≠b := fun eq => hp' (eq ▸ p.start_mem_support)
    rw [hy' _ hp']; simp [x',add,hjb]

def SWShapeNoFork {n L : ℕ} (G : SimpleGraph (Fin n)) (c : (cycleGraph L).Copy G) : Prop := ∀ (o : Fin L) (t : Fin n) (p : G.Walk (c o) t), p.IsPath → (∀ a ∈ p.support, a≠c o → a ∉ Set.range c) → ∀ v w, G.Adj t v → G.Adj t w → v ∉ Set.range c → w ∉ Set.range c → v ∉ p.support → w ∉ p.support → v=w

theorem swShapeNoFork {n L : ℕ} (G : SimpleGraph (Fin n)) (hL : 3 ≤ L) (c : (cycleGraph L).Copy G) (hs : SpectralWegner3Sqrt2.SpectralRadiusLe G (3 / Real.sqrt 2)) : SWShapeNoFork G c := by
  intro o t p hp hmeet v w ev ew hv hw hvp hwp
  obtain ⟨x,ht,hx⟩ := swShapeCycleSeed G hL c o
  obtain ⟨y,hy,hz⟩ := along p hp x ht (fun a ha hne => hx _ (hmeet a ha hne))
  by_contra h
  exact fork hy ev ew h ((hz v hvp).trans (hx v hv)) ((hz w hwp).trans (hx w hw)) hs
