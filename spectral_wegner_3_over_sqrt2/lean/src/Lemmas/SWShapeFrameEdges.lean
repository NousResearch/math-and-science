import Lemmas.SWShapeSpanningFrame
import Lemmas.SWShapeCoreLocal
open SimpleGraph
private abbrev Pt {L} (h : Fin L → ℕ) := Σ i : Fin L, Fin (h i+1)
private def dep {L} {h : Fin L → ℕ} (a : Pt h) := a.2.val
private theorem coordEq {L} {h : Fin L → ℕ} {a b : Pt h} (e : a.1=b.1) (f : dep a=dep b) : a=b := Sigma.ext e ((Fin.heq_ext_iff (by rw [e])).mpr f)
private theorem sameStep {n L} {G : SimpleGraph (Fin n)} {c : (cycleGraph L).Copy G} {h : Fin L → ℕ} (F : SWShapeFrame G c h) {a b : Pt h} (ei : a.1=b.1) (ed : dep a+1=dep b) : G.Adj (F.emb a) (F.emb b) := by
  obtain ⟨i,a⟩:=a; obtain ⟨j,b⟩:=b; dsimp at ei; subst j; exact F.step i a b ed
private theorem noBad {n L} {G : SimpleGraph (Fin n)} {c : (cycleGraph L).Copy G} {h : Fin L → ℕ} (F : SWShapeFrame G c h) (thin : SWShapeThin G) (hL : 3≤L) (a b : Pt h) (e : G.Adj (F.emb a) (F.emb b)) (bad : ¬(a.1=b.1 ∧ (dep a+1=dep b ∨ dep b+1=dep a))) (positive : 0<dep a) : False := by
  classical
  let t (i : Fin L) := max (if i=a.1 then dep a else 0) (if i=b.1 then dep b else 0)
  have tmax (i : Fin L) : t i ≤ h i := by
    have ha := a.2.isLt; have hb := b.2.isLt; unfold t; split_ifs with h1 h2 h2 <;> subst_vars <;> simp_all [dep]
  let V := {u : Pt h // dep u ≤ t u.1}
  let f : V ↪ Fin n := (Function.Embedding.subtype _).trans F.emb
  let p (i : Fin L) (j : ℕ) (hj : j≤t i) : V := ⟨⟨i,⟨j,by have := tmax i; omega⟩⟩,hj⟩
  have step (i : Fin L) (s u : ℕ) (hs : s≤t i) (hu : u≤t i) (he : s+1=u) : G.Adj (f (p i s hs)) (f (p i u hu)) := F.step i _ _ he
  have neD (u v : V) (hc : dep u.val ≠ dep v.val) : u≠v := fun hh => hc (congrArg (fun x : V => dep x.val) hh)
  let A : V := ⟨a,by simp [t]⟩
  let B : V := ⟨b,by simp [t]⟩
  have roots (i : Fin L) : ∃ x y : V, G.Adj (f (p i 0 (Nat.zero_le _))) (f x) ∧ G.Adj (f (p i 0 (Nat.zero_le _))) (f y) ∧ x≠y ∧ dep x.val=0 ∧ dep y.val=0 := by
    have hd : 1 < ((cycleGraph L).neighborFinset i).card := by
      obtain ⟨N,hN⟩ := Nat.exists_eq_add_of_le hL; rw [Nat.add_comm] at hN; subst L; rw [card_neighborFinset_eq_degree,cycleGraph_degree_three_le]; decide
    obtain ⟨u,hu,v,hv,huv⟩ := Finset.one_lt_card.mp hd
    refine ⟨p u 0 (Nat.zero_le _),p v 0 (Nat.zero_le _),?_,?_,fun eq => huv (congrArg (fun w : V => w.val.1) eq),rfl,rfl⟩
    · change G.Adj (F.emb ⟨i,0⟩) (F.emb ⟨u,0⟩); rw [F.root,F.root]; exact c.toHom.map_rel' ((mem_neighborFinset ..).mp hu)
    · change G.Adj (F.emb ⟨i,0⟩) (F.emb ⟨v,0⟩); rw [F.root,F.root]; exact c.toHom.map_rel' ((mem_neighborFinset ..).mp hv)
  have two (w : V) : ∃ x y, G.Adj (f w) (f x) ∧ G.Adj (f w) (f y) ∧ x≠y := by
    let i := w.val.1
    let j := dep w.val
    have hj : j ≤ t i := w.property
    have ew : p i j hj = w := Subtype.ext (coordEq rfl rfl)
    rw [← ew]
    by_cases hz : j=0
    · obtain ⟨x,y,hx,hy,hn,_,_⟩ := roots i; exact ⟨x,y,by simpa [hz] using hx,by simpa [hz] using hy,hn⟩
    let prev := p i (j-1) (by omega)
    have he := (step i (j-1) j (by omega) hj (by omega)).symm
    by_cases mid : j < t i
    · exact ⟨prev,p i (j+1) (by omega),he,step _ _ _ _ _ rfl,neD _ _ (by change j-1 ≠ j+1; omega)⟩
    have tip : (p i j hj = A ∨ p i j hj = B) := by
      have ht : t i = j := by omega
      dsimp only [t] at ht
      rcases le_total (if i=a.1 then dep a else 0) (if i=b.1 then dep b else 0) with hab|hab
      · rw [max_eq_right hab] at ht; split_ifs at ht with ib
        · exact Or.inr (Subtype.ext (coordEq ib ht.symm))
        · omega
      · rw [max_eq_left hab] at ht; split_ifs at ht with ia
        · exact Or.inl (Subtype.ext (coordEq ia ht.symm))
        · omega
    rcases tip with tip|tip
    · refine ⟨prev,B,he,tip ▸ e,?_⟩
      intro eq; apply bad
      have e1 := congrArg (fun v : V => v.val.1) tip; have e2 := congrArg (fun v : V => v.val.1) eq
      have e3 := congrArg (fun v : V => dep v.val) tip; have e4 := congrArg (fun v : V => dep v.val) eq
      change i=a.1 at e1; change i=b.1 at e2; change j=dep a at e3; change j-1=dep b at e4
      exact ⟨e1.symm.trans e2,Or.inr (by omega)⟩
    · refine ⟨prev,A,he,tip ▸ e.symm,?_⟩
      intro eq; apply bad
      have e1 := congrArg (fun v : V => v.val.1) tip; have e2 := congrArg (fun v : V => v.val.1) eq
      have e3 := congrArg (fun v : V => dep v.val) tip; have e4 := congrArg (fun v : V => dep v.val) eq
      change i=b.1 at e1; change i=a.1 at e2; change j=dep b at e3; change j-1=dep a at e4
      exact ⟨e2.symm.trans e1,Or.inl (by omega)⟩
  have hh : 1 ≤ t a.1 := by have := A.property; change dep a ≤ t a.1 at this; omega
  obtain ⟨u,v,hu,hv,huv,h0,h0'⟩ := roots a.1
  exact swShapeCoreLocal thin f two _ u v (p a.1 1 hh) hu hv (step _ _ _ _ _ rfl) huv (neD _ _ (by change dep u.val ≠ 1; omega)) (neD _ _ (by change dep v.val ≠ 1; omega))
private theorem adjCirc {L : ℕ} (hL : 3 ≤ L) (i j : Fin L) : (cycleGraph L).Adj i j ↔ swCirc L i.val j.val=1 := by
  obtain ⟨N,hN⟩ := Nat.exists_eq_add_of_le hL
  rw [Nat.add_comm] at hN; subst L
  rw [cycleGraph_adj]
  have hi := i.isLt; have hj := j.isLt
  have sub (a b : Fin (N+3)) : (a-b).val = if b.val ≤ a.val then a.val-b.val else N+3-b.val+a.val := by
    split_ifs with h
    · exact Fin.sub_val_of_le h
    · rw [Fin.val_sub,Nat.mod_eq_of_lt (by have := b.isLt; omega)]
  simp only [Fin.ext_iff,sub,Fin.val_one,swCirc]; split_ifs <;> omega

theorem swShapeFrameEdges {n L : ℕ} (G : SimpleGraph (Fin n)) (hL : 3 ≤ L) (c : (cycleGraph L).Copy G) (hInd : ∀ i j, G.Adj (c i) (c j) ↔ (cycleGraph L).Adj i j) (thin : SWShapeThin G) {h : Fin L → ℕ} (F : SWShapeFrame G c h) : ∀ a b, G.Adj (F.emb a) (F.emb b) ↔ (if a.1=b.1 then Nat.dist a.2.val b.2.val else a.2.val+b.2.val+swCirc L a.1.val b.1.val)=1 := by
  intro a b
  have rt (v : Pt h) (hv : dep v=0) : F.emb v = c v.1 := Eq.trans (congrArg F.emb (coordEq (b:=⟨v.1,0⟩) rfl hv)) (F.root _)
  by_cases hab : a.1=b.1
  · rw [ite_eq_left hab]; change _ ↔ Nat.dist (dep a) (dep b)=1
    constructor
    · intro he; by_contra hn
      have H : ¬(dep a+1=dep b ∨ dep b+1=dep a) := by unfold Nat.dist at hn; omega
      by_cases pa : 0 < dep a
      · exact noBad F thin hL a b he (fun z => H z.2) pa
      by_cases pb : 0 < dep b
      · exact noBad F thin hL b a he.symm (fun z => H z.2.symm) pb
      exact he.ne (congrArg F.emb (coordEq hab (by omega)))
    · intro he; unfold Nat.dist at he
      rcases (show dep a+1=dep b ∨ dep b+1=dep a by omega) with ha|hb
      · exact sameStep F hab ha
      · exact (sameStep F hab.symm hb).symm
  · rw [ite_eq_right hab]; change _ ↔ dep a+dep b+swCirc L a.1.val b.1.val=1
    have hd : 0 < swCirc L a.1.val b.1.val := by
      have h1:=a.1.isLt; have h2:=b.1.isLt; have hne := fun (e : a.1.val=b.1.val) => hab (Fin.ext e); unfold swCirc; omega
    constructor
    · intro he
      by_cases pa : 0<dep a
      · exact (noBad F thin hL a b he (fun z => hab z.1) pa).elim
      by_cases pb : 0<dep b
      · exact (noBad F thin hL b a he.symm (fun z => hab z.1.symm) pb).elim
      rw [rt a (by omega),rt b (by omega),hInd,adjCirc hL] at he; omega
    · intro he; rw [rt a (by omega),rt b (by omega),hInd,adjCirc hL]; omega
