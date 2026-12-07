import Lemmas.SWCombSites
import Lemmas.SWCombBudgetCert
open SpectralWegner3Sqrt2 SimpleGraph
namespace SWComb
abbrev V (N P a : ℕ) := Fin N ⊕ Fin a × Fin P
def label (N P a : ℕ) : V N P a ≃ Fin (N+a*P) := (Equiv.sumCongr (Equiv.refl _) finProdFinEquiv).trans finSumFinEquiv
variable {N P a : ℕ} (f : Fin P ↪ Fin N)
def edge : V N P a → V N P a → Prop
  | .inl i, .inl j => swCirc N i.val j.val=1
  | .inl i, .inr (s,j) => i=f j ∧ s.val=0
  | .inr (s,j), .inl i => i=f j ∧ s.val=0
  | .inr (s,i), .inr (t,j) => i=j ∧ (s.val+1=t.val ∨ t.val+1=s.val)
def graph : SimpleGraph (Fin (N+a*P)) where
  Adj i j := edge f ((label N P a).symm i) ((label N P a).symm j)
  symm := ⟨by intro u v; generalize (label N P a).symm u=x; generalize (label N P a).symm v=y; cases x with
            | inl i => cases y with
                       | inl j => simp [edge,swCirc,add_comm]
                       | inr j => simp [edge]
            | inr i => cases y with
                       | inl j => simp [edge]
                       | inr j => simp [edge,eq_comm,or_comm]⟩
  loopless := ⟨by intro u; generalize (label N P a).symm u=x; cases x <;> simp [edge,swCirc]⟩
@[simp] theorem adj_label (u v : V N P a) : (graph (a:=a) f).Adj (label N P a u) (label N P a v) ↔ edge f u v := by simp [graph]
def site : V N P a → Fin N | .inl i => i | .inr (_,j) => f j
def level : V N P a → ℕ | .inl _ => 0 | .inr (s,_) => s.val+1

private theorem cyclePath {N : ℕ} (hN : 3 ≤ N) {m : ℕ} {G : SimpleGraph (Fin m)} (b : Fin N → Fin m) (adj : ∀ i j, swCirc N i.val j.val=1 → G.Adj (b i) (b j)) (i j : Fin N) : G.Reachable (b i) (b j) ∧ G.dist (b i) (b j) ≤ swCirc N i.val j.val := by
  generalize hd : swCirc N i.val j.val = d
  induction d using Nat.strong_induction_on generalizing i with
  | h d ih =>
    by_cases eq : i=j
    · subst j; exact ⟨.refl _,by simp⟩
    obtain ⟨_,hn,hp,_,_,red⟩ := steps hN i j
    have H : ∃ t : Fin N, swCirc N i.val t.val=1 ∧ swCirc N t.val j.val+1=d := by
      rcases red eq with e|e; exact ⟨nextSite i,hn,by omega⟩; exact ⟨prevSite i,hp,by omega⟩
    obtain ⟨t,ht,ht'⟩ := H
    obtain ⟨R,D⟩ := ih (swCirc N t.val j.val) (by omega) t rfl
    have E := adj i t ht
    have T := E.reachable.dist_triangle_left (b j); rw [dist_eq_one_iff_adj.mpr E] at T
    exact ⟨E.reachable.trans R,by omega⟩

theorem boundDist (hN : 3 ≤ N) (u v : V N P a) : (graph f).Reachable (label N P a u) (label N P a v) ∧ (graph f).dist (label N P a u) (label N P a v) ≤ level u+level v+swCirc N (site f u).val (site f v).val := by
  let b (i : Fin N) := label N P a (.inl i)
  let H := graph (a:=a) f
  have B (i j : Fin N) := cyclePath hN (G:=H) b (fun x y h => (adj_label f _ _).2 h) i j
  have leg (i : Fin P) (s : ℕ) (hs : s<a) : H.Reachable (b (f i)) (label N P a (.inr (⟨s,hs⟩,i))) ∧ H.dist (b (f i)) (label N P a (.inr (⟨s,hs⟩,i))) ≤ s+1 := by
    induction s with
    | zero => have E : H.Adj (b (f i)) (label N P a (.inr (⟨0,hs⟩,i))) := (adj_label f _ _).2 ⟨rfl,rfl⟩
              exact ⟨E.reachable, (dist_eq_one_iff_adj.mpr E).le⟩
    | succ s ih =>
      obtain ⟨R,D⟩ := ih (by omega)
      have E : H.Adj (label N P a (.inr (⟨s,by omega⟩,i))) (label N P a (.inr (⟨s+1,hs⟩,i))) := (adj_label f _ _).2 ⟨rfl,Or.inl rfl⟩
      have T := R.dist_triangle_left (label N P a (.inr (⟨s+1,hs⟩,i))); rw [dist_eq_one_iff_adj.mpr E] at T
      exact ⟨R.trans E.reachable,by omega⟩
  have walk (w : V N P a) : H.Reachable (b (site f w)) (label N P a w) ∧ H.dist (b (site f w)) (label N P a w) ≤ level w := by cases w with
    | inl i => exact ⟨.refl _,by simp [b,site,level]⟩
    | inr s => exact leg s.2 s.1.val s.1.isLt
  obtain ⟨Ru,Du⟩ := walk u; obtain ⟨Rv,Dv⟩ := walk v; obtain ⟨R,D⟩ := B (site f u) (site f v)
  have T := Ru.symm.dist_triangle_left (label N P a v); have T' := R.dist_triangle_left (label N P a v)
  rw [SimpleGraph.dist_comm (u:=label N P a u) (v:=b (site f u))] at T
  exact ⟨(Ru.symm.trans R).trans Rv,by change H.dist _ _ ≤ _; omega⟩
end SWComb
