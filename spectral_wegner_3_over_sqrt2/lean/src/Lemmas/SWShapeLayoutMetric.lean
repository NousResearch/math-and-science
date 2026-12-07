import Lemmas.SWBase
open SimpleGraph
namespace SWShapeGeom
private abbrev Pt {L : ℕ} (h : Fin L → ℕ) := Σ i : Fin L, Fin (h i + 1)
private def D {L : ℕ} {h : Fin L → ℕ} (u v : Pt h) := if u.1 = v.1 then Nat.dist u.2.val v.2.val else u.2.val + v.2.val + swCirc L u.1.val v.1.val
private theorem circleTriangle {L : ℕ} (a b c : Fin L) : swCirc L a.val c.val ≤ swCirc L a.val b.val + swCirc L b.val c.val := by
  have ha := a.isLt; have hb := b.isLt; have hc := c.isLt
  unfold swCirc; omega
private theorem tri {L : ℕ} {h : Fin L → ℕ} (x y z : Pt h) : D x z ≤ D x y + D y z := by
  obtain ⟨a,x⟩ := x; obtain ⟨b,y⟩ := y; obtain ⟨c,z⟩ := z
  have ht := circleTriangle a b c
  by_cases hab : a=b <;> by_cases hac : a=c <;> by_cases hbc : b=c <;> subst_vars <;> simp_all [D,Nat.dist,swCirc] <;> omega
private theorem selfD {L : ℕ} {h : Fin L → ℕ} (x : Pt h) : D x x = 0 := by simp [D]
private theorem zeroD {L : ℕ} {h : Fin L → ℕ} (x y : Pt h) (hd : D x y = 0) : x=y := by
  obtain ⟨a,x⟩ := x; obtain ⟨b,y⟩ := y
  by_cases H : a=b
  · subst b; congr 1; apply Fin.ext; simp [D,Nat.dist] at hd; omega
  · have ne := fun (e : a.val=b.val) => H (Fin.ext e)
    have ha := a.isLt; have hb := b.isLt
    simp [D,H,swCirc] at hd; omega
private theorem cstep {L : ℕ} (a b : Fin L) (hne : a ≠ b) : ∃ c : Fin L, swCirc L a.val c.val = 1 ∧ swCirc L c.val b.val < swCirc L a.val b.val := by
  have hl := a.isLt; have hj := b.isLt
  have hne' := fun hh : a.val = b.val => hne (Fin.ext hh)
  let p : Fin L := if h : a.val+1<L then ⟨a.val+1,h⟩ else ⟨0,by omega⟩
  let m : Fin L := if h : 0<a.val then ⟨a.val-1,by omega⟩ else ⟨L-1,by omega⟩
  by_cases H : swCirc L p.val b.val < swCirc L a.val b.val
  · refine ⟨p,?_,H⟩; dsimp [p]; split <;> simp only [Fin.val_mk,swCirc] <;> omega
  · refine ⟨m,?_,?_⟩
    · dsimp [m]; split <;> simp only [Fin.val_mk,swCirc] <;> omega
    · dsimp [m,p] at *; split at H <;> split <;> simp only [Fin.val_mk,swCirc] at * <;> omega
private theorem descent {L : ℕ} {h : Fin L → ℕ} (u v : Pt h) (hu : 0<D u v) : ∃ w : Pt h, D u w=1 ∧ D w v < D u v := by
  obtain ⟨a,x⟩ := u; obtain ⟨b,y⟩ := v
  have hx := x.isLt; have hy := y.isLt
  by_cases hab : a=b
  · subst b; simp [D,Nat.dist] at hu
    by_cases hxy : x.val < y.val
    · refine ⟨⟨a,⟨x.val+1,by omega⟩⟩,?_,?_⟩ <;> simp [D,Nat.dist] <;> omega
    · refine ⟨⟨a,⟨x.val-1,by omega⟩⟩,?_,?_⟩ <;> simp [D,Nat.dist] <;> omega
  · by_cases hp : 0<x.val
    · refine ⟨⟨a,⟨x.val-1,by omega⟩⟩,?_,?_⟩ <;> simp only [D,ite_true,ite_false,hab,Fin.val_mk,Nat.dist] <;> omega
    · have hzero : x = 0 := Fin.val_eq_zero_iff.mp (by omega)
      subst x
      obtain ⟨c,hs,hh⟩ := cstep a b hab
      have hac : a≠c := by intro e; subst c; simp [swCirc] at hs
      refine ⟨⟨c,⟨0,by omega⟩⟩,?_,?_⟩
      · simp [D,hac,hs]
      · by_cases hcb : c=b
        · subst c; simp [D,Nat.dist,hab] at *; omega
        · simp [D,hab,hcb]; omega
private theorem metric {V : Type} (G : SimpleGraph V) (hc : G.Connected) (d : V → V → ℕ) (ds : ∀ u, d u u=0) (dz : ∀ u v, d u v = 0 → u=v) (dt : ∀ u v w, d u w ≤ d u v+d v w) (de : ∀ u v, G.Adj u v ↔ d u v = 1) (dd : ∀ u v, 0<d u v → ∃ w, d u w=1 ∧ d w v < d u v) : ∀ u v, G.dist u v = d u v := by
  have lower {u v} (p : G.Walk u v) : d u v ≤ p.length := by
    induction p with
    | nil => simp [ds]
    | @cons a b c e p ih => have t := dt a b c; have he := (de a b).mp e; rw [Walk.length_cons]; omega
  have upper (k : ℕ) : ∀ u v, d u v=k → G.dist u v ≤ k := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro u v hk
      by_cases h0 : k=0
      · have := dz u v (hk.trans h0); subst v; simp
      · obtain ⟨w, hw, hw'⟩ := dd u v (by omega)
        have hyp := ih (d w v) (by omega) w v rfl
        have e := (de u w).mpr hw
        have t := e.reachable.dist_triangle_left v
        have h1 := SimpleGraph.dist_eq_one_iff_adj.mpr e
        omega
  intro u v
  obtain ⟨p,hp⟩ := (hc.preconnected u v).exists_walk_length_eq_dist
  exact Nat.le_antisymm (upper _ u v rfl) (hp ▸ lower p)
end SWShapeGeom
open SWShapeGeom

theorem swShapeLayoutMetric {n L : ℕ} {G : SimpleGraph (Fin n)} {h : Fin L → ℕ} (hL : 3 ≤ L) (hc : G.Connected) (e : Fin n ≃ (Σ i : Fin L, Fin (h i + 1))) (he : ∀ u v, G.Adj u v ↔ (if (e u).1 = (e v).1 then Nat.dist (e u).2.val (e v).2.val else (e u).2.val + (e v).2.val + swCirc L (e u).1.val (e v).1.val) = 1) : Nonempty (SWModel G L h) := by
  refine ⟨⟨hL,e,hc.preconnected,?_⟩⟩
  apply metric G hc (fun u v => D (e u) (e v)) (fun u => selfD _) (fun u v hz => e.injective (zeroD _ _ hz)) (fun u v w => tri _ _ _) he
  intro u v hpos
  obtain ⟨w,ha,hb⟩ := descent (e u) (e v) hpos
  exact ⟨e.symm w,by simpa using ha,by simpa using hb⟩
