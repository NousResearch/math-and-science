import Lemmas.SWShapeNoFork
open SimpleGraph

structure SWShapeFrame {n L : ℕ} (G : SimpleGraph (Fin n)) (c : (cycleGraph L).Copy G) (h : Fin L → ℕ) where
  emb : (Σ i : Fin L, Fin (h i + 1)) ↪ Fin n
  root : ∀ i, emb ⟨i,0⟩ = c i
  step : ∀ i (a b : Fin (h i + 1)), a.val+1=b.val → G.Adj (emb ⟨i,a⟩) (emb ⟨i,b⟩)

theorem swShapeNoEmptyFrame : ∃ (G : SimpleGraph (Fin 1)) (c : (cycleGraph 0).Copy G), G.Connected ∧ SWShapeNoFork G c ∧ ∀ (h : Fin 0 → ℕ) (F : SWShapeFrame G c h), ¬Function.Surjective F.emb := by
  let G := cycleGraph 1
  let c : (cycleGraph 0).Copy G := ⟨⟨Fin.elim0,fun {i} => i.elim0⟩,fun i => i.elim0⟩
  refine ⟨G,c,connected_cycleGraph_add_one,fun o => o.elim0,?_⟩
  intro h F hf
  obtain ⟨a,_⟩ := hf 0
  exact a.1.elim0

private theorem atTip {n L : ℕ} {G : SimpleGraph (Fin n)} {c : (cycleGraph L).Copy G} {h : Fin L → ℕ} (F : SWShapeFrame G c h) (hf : SWShapeNoFork G c) (i : Fin L) (d : Fin (h i+1)) (v : Fin n) (hv : v ∉ Set.range F.emb) (edge : G.Adj (F.emb ⟨i,d⟩) v) : d.val = h i := by
  by_contra hn
  have hd := d.isLt
  let tip : Fin (h i+1) := ⟨d.val+1,by omega⟩
  let pos (k : Fin (d.val+1)) : Fin (h i+1) := ⟨k.val,by have := k.isLt; omega⟩
  let f : pathGraph (d.val+1) →g G := ⟨fun k => F.emb ⟨i,pos k⟩,by
    intro a b hab
    rcases pathGraph_adj.mp hab with e|e
    · exact F.step i _ _ e
    · exact (F.step i _ _ e).symm⟩
  have inj : Function.Injective f := by
    intro a b he
    have ee := F.emb.injective he
    exact Fin.ext (congrArg (fun x : Σ j, Fin (h j+1) => x.2.val) ee)
  obtain ⟨p,hp⟩ := (connected_pathGraph_add_one d.val).exists_isPath 0 (Fin.last d.val)
  let w := p.map f
  have H (u : Fin n) (hu : u ∈ w.support) : ∃ k : Fin (d.val+1), f k=u := by
    change u ∈ (p.map f).support at hu
    rw [Walk.support_map,List.mem_map] at hu
    obtain ⟨k,_,he⟩ := hu; exact ⟨k,he⟩
  have zero : f 0 = c i := F.root i
  have tipOff : F.emb ⟨i,tip⟩ ∉ Set.range c := by
    rintro ⟨j,eq⟩; rw [← F.root] at eq
    have e := congrArg (fun x : Σ j, Fin (h j+1) => x.2.val) (F.emb.injective eq)
    change 0=d.val+1 at e; omega
  have tipOut : F.emb ⟨i,tip⟩ ∉ w.support := by
    intro hmem; obtain ⟨k,eq⟩ := H _ hmem
    have e := congrArg (fun x : Σ j, Fin (h j+1) => x.2.val) (F.emb.injective eq)
    change k.val=d.val+1 at e; have := k.isLt; omega
  have hvOff : v ∉ Set.range c := by rintro ⟨j,rfl⟩; exact hv ⟨⟨j,0⟩,F.root j⟩
  have hvOut : v ∉ w.support := by intro hh; obtain ⟨k,rfl⟩ := H _ hh; exact hv ⟨⟨i,pos k⟩,rfl⟩
  have meets (u : Fin n) (hu : u ∈ w.support) (hne : u≠f 0) : u ∉ Set.range c := by
    obtain ⟨k,rfl⟩ := H _ hu
    rintro ⟨j,eq⟩; rw [← F.root] at eq
    have e := congrArg (fun x : Σ j, Fin (h j+1) => x.2.val) (F.emb.injective eq)
    change 0=k.val at e
    exact hne (congrArg f (Fin.ext e.symm))
  have m := hf i _ (w.copy zero rfl) ((w.isPath_copy ..).mpr (hp.map inj)) (by simp only [Walk.support_copy,← zero]; exact meets) (F.emb ⟨i,tip⟩) v (F.step i d tip rfl) edge tipOff hvOff (by simpa only [Walk.support_copy] using tipOut) (by simpa only [Walk.support_copy] using hvOut)
  exact hv ⟨⟨i,tip⟩,m⟩

private theorem grow {n L} {G : SimpleGraph (Fin n)} {c : (cycleGraph L).Copy G} {h : Fin L → ℕ} (F : SWShapeFrame G c h) (i : Fin L) (v : Fin n) (hv : v ∉ Set.range F.emb) (edge : G.Adj (F.emb ⟨i,Fin.last (h i)⟩) v) : ∃ h' : Fin L → ℕ, Nonempty (SWShapeFrame G c h') ∧ (∑ j, (h' j+1)) = (∑ j,(h j+1))+1 := by
  classical
  let H (j : Fin L) := h j + (if j=i then 1 else 0)
  let f (a : Σ j,Fin (H j+1)) := if hi : a.2.val ≤ h a.1 then F.emb ⟨a.1,⟨a.2.val,by omega⟩⟩ else v
  have inj : Function.Injective f := by
    rintro ⟨a,s⟩ ⟨b,t⟩ he
    have hs:=s.isLt; have ht:=t.isLt; dsimp [H] at hs ht
    dsimp only [f] at he; split_ifs at he with h1 h2 h2
    · have eq := F.emb.injective he
      have e1 : a=b := congrArg (fun x : Σ j,Fin (h j+1) => x.1) eq
      have e2 : s.val=t.val := congrArg (fun x : Σ j,Fin (h j+1) => x.2.val) eq
      exact Sigma.ext e1 ((Fin.heq_ext_iff (congrArg (fun j => H j+1) e1)).mpr e2)
    · exact (hv ⟨_,he⟩).elim
    · exact (hv ⟨_,he.symm⟩).elim
    · change ¬s.val ≤ h a at h1; change ¬t.val ≤ h b at h2
      have ea : a=i := by by_contra hne; simp [hne] at hs; omega
      have eb : b=i := by by_contra hne; simp [hne] at ht; omega
      subst a; subst b; simp at hs ht
      have ed : s.val=t.val := by omega
      exact Sigma.ext rfl ((Fin.heq_ext_iff rfl).mpr ed)
  have step (j : Fin L) (a b : Fin (H j+1)) (hab : a.val+1=b.val) : G.Adj (f ⟨j,a⟩) (f ⟨j,b⟩) := by
    have ha:=a.isLt; have hb:=b.isLt; dsimp [H] at ha hb
    by_cases hb' : b.val ≤ h j
    · have ha' : a.val ≤ h j := by omega
      simpa [f,ha',hb'] using F.step j ⟨a.val,by omega⟩ ⟨b.val,by omega⟩ hab
    · have eq : j=i := by by_contra hne; simp [hne] at hb; omega
      subst j; simp at hb
      have ha' : a.val ≤ h i := by omega
      have heq : (⟨a.val,by omega⟩ : Fin (h i+1)) = Fin.last (h i) := Fin.ext (by change a.val=h i; omega)
      simpa [f,ha',hb',heq] using edge
  let F' : SWShapeFrame G c H := ⟨⟨f,inj⟩,fun j => by simpa [f] using F.root j,step⟩
  refine ⟨H,⟨F'⟩,?_⟩
  simp [H,show ∀ j, h j+(if j=i then 1 else 0)+1=(h j+1)+(if j=i then 1 else 0) by intros; omega,Finset.sum_add_distrib]

theorem swShapeSpanningFramePositive {n L : ℕ} (G : SimpleGraph (Fin n)) (hL : 0 < L) (c : (cycleGraph L).Copy G) (hc : G.Connected) (hf : SWShapeNoFork G c) : ∃ (h : Fin L → ℕ) (F : SWShapeFrame G c h), Function.Surjective F.emb := by
  classical
  let P (s : ℕ) := ∃ h : Fin L → ℕ, Nonempty (SWShapeFrame G c h) ∧ (∑ j, (h j+1))=s
  let z (_ : Fin L) := 0
  let seed : SWShapeFrame G c z := by
    refine ⟨⟨fun a => c a.1,?_⟩,fun _ => rfl,?_⟩
    · rintro ⟨i,a⟩ ⟨j,b⟩ eq
      have e : i=j := c.injective eq
      subst j
      have ab : a=b := @Subsingleton.elim (Fin 1) _ a b
      subst b; rfl
    · intro i a b he; have ha:=a.isLt; have hb:=b.isLt; change _ < 1 at ha hb; omega
  have bound (h : Fin L → ℕ) (F : SWShapeFrame G c h) : (∑ j,(h j+1)) ≤ n := by simpa [Fintype.card_sigma] using Fintype.card_le_of_injective F.emb F.emb.injective
  have spec : P (Nat.findGreatest P n) := Nat.findGreatest_spec (P:=P) (bound z seed) ⟨z,⟨seed⟩,rfl⟩
  obtain ⟨h,⟨F⟩,hs⟩ := spec
  refine ⟨h,F,fun v => ?_⟩
  by_contra hv
  have hu : v ∉ Set.range F.emb := hv
  have frontier : ∃ a w, w ∉ Set.range F.emb ∧ G.Adj (F.emb a) w := by
    by_contra! no
    have closed {x y} (hx : x ∈ Set.range F.emb) (he : G.Adj x y) : y ∈ Set.range F.emb := by
      obtain ⟨a,rfl⟩ := hx; by_contra hn; exact no a y hn he
    have all {x y} (p : G.Walk x y) (hx : x ∈ Set.range F.emb) : y ∈ Set.range F.emb := by
      induction p with
      | nil => exact hx
      | cons e p ih => exact ih (closed hx e)
    let i : Fin L := ⟨0,hL⟩
    obtain ⟨w⟩ := hc.preconnected (F.emb ⟨i,0⟩) v
    exact hu (all w ⟨_,rfl⟩)
  obtain ⟨⟨i,d⟩,w,hw,he⟩ := frontier
  have hd : d=Fin.last (h i) := Fin.ext (atTip F hf i d w hw he)
  rw [hd] at he
  obtain ⟨t,⟨F'⟩,ht⟩ := grow F i w hw he
  exact Nat.findGreatest_is_greatest (by omega : Nat.findGreatest P n < ∑ j,(t j+1)) (bound t F') ⟨t,⟨F'⟩,rfl⟩
