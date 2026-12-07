import Mathlib
open scoped Classical
namespace SpectralWegner3Sqrt2
noncomputable def SpectralRadiusLe {n : ℕ} (G : SimpleGraph (Fin n)) (r : ℝ) : Prop := ∀ x : Fin n → ℝ, (∑ u : Fin n, ∑ v : Fin n, if G.Adj u v then x u * x v else 0) ≤ r * ∑ u : Fin n, (x u)^2
def graphPower {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ G.Reachable u v ∧ G.dist u v ≤ k
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.1.symm, by rw [SimpleGraph.dist_comm]; exact h.2.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩
def IsCliqueIn {n : ℕ} (G : SimpleGraph (Fin n)) (C : Finset (Fin n)) : Prop := ∀ u ∈ C, ∀ v ∈ C, u ≠ v → G.Adj u v
def HasProperColoring {n : ℕ} (G : SimpleGraph (Fin n)) (c : ℕ) : Prop := ∃ f : Fin n → Fin c, ∀ u v : Fin n, G.Adj u v → f u ≠ f v
end SpectralWegner3Sqrt2
open SpectralWegner3Sqrt2
def swWin {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) (r : ℝ) : Prop := ∃ (m : ℕ) (H : SimpleGraph (Fin m)) (C : Finset (Fin m)), SpectralRadiusLe H r ∧ IsCliqueIn (graphPower H k) C ∧ HasProperColoring (graphPower G k) C.card
def swAdmits (k : ℕ) (r : ℝ) (b : ℕ) : Prop := ∃ (m : ℕ) (H : SimpleGraph (Fin m)) (C : Finset (Fin m)), SpectralRadiusLe H r ∧ IsCliqueIn (graphPower H k) C ∧ b ≤ C.card
def swOn {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (c : ℕ) : Prop := ∃ f : ↥S → Fin c, ∀ u v, G.Adj u.val v.val → f u ≠ f v
def swLater {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (d : Fin n → ℕ) : Prop := ∀ v ∉ S, ∀ x y, G.Adj v x → G.Adj v y → (x ∈ S ∨ d x ≤ d v) → (y ∈ S ∨ d y ≤ d v) → x ≠ y → G.Adj x y
def swCirc (L i j : ℕ) : ℕ := min (i-j+(j-i)) (L-(i-j+(j-i)))
structure SWModel {n : ℕ} (G : SimpleGraph (Fin n)) (L : ℕ) (h : Fin L → ℕ) where
  three : 3 ≤ L
  coord : Fin n ≃ (Σ i : Fin L, Fin (h i + 1))
  reach : ∀ u v, G.Reachable u v
  dist : ∀ u v, G.dist u v = if (coord u).1 = (coord v).1 then Nat.dist (coord u).2.val (coord v).2.val else (coord u).2.val + (coord v).2.val + swCirc L (coord u).1.val (coord v).1.val
noncomputable def swKeep {n L : ℕ} {G : SimpleGraph (Fin n)} {h : Fin L → ℕ} (M : SWModel G L h) (k : ℕ) : Finset (Fin n) := Finset.univ.filter fun v => 2 * (M.coord v).2.val < k
def swPacked (L : ℕ) (h : Fin L → ℕ) : Prop := (∀ i, 2*h i < L) ∧ ∀ i j, i ≠ j → 0 < h i → 0 < h j → h i + h j + 1 + (if 2 ≤ min (h i) (h j) then 1 else 0) ≤ swCirc L i.val j.val
def swTier {L : ℕ} (h : Fin L → ℕ) := min 4 (Finset.univ.sup h)
def swCd (x y : ℕ) := (x+y-1)/y
def swF (v a : ℕ) := swCd v (v/a)
def swT (k B : ℕ) := if B=4 then (k-1)/2 else min B ((k-1)/2)
def swA (n k T p : ℕ) := if 2*p ≤ n then swCd (p*(k-2*T)) n + T else swCd (p*(k-2)) n + 1
def swPairCap (k h g : ℕ) := let N := 2*k+1-4*h; let N' := 2*k+1-2*h; let P := N/g; let t := N'/g; let P' := if t%2=1 then t else t-1; max (if 3 ≤ N ∧ 1 ≤ P then N+h*P else 0) (if 3 ≤ N' ∧ 1 ≤ P' then N'+h*P' else 0)
def swPairs (B : ℕ) : List (ℕ × ℕ) := if B=2 then [(1,7)] else if B=3 then [(1,6),(2,10)] else if B=4 then [(1,5),(2,9)] else []
def swW (k B : ℕ) := (swPairs B).foldl (fun w e => max w (swPairCap k e.1 e.2)) (2*k+1)
def swFits (n k B p : ℕ) : Prop := let T := swT k B; let a := swA n k T p; n*(T+1) ≤ p*(2*T+4) ∧ p ≤ n ∧ 1 ≤ a ∧ a ≤ p ∧ swF n (k+1) + swF p a ≤ swW k B
def swExc (k n : ℕ) : Prop := (k=5 ∧ n=17) ∨ (k=7 ∧ n=23) ∨ (k=9 ∧ n=29)
noncomputable def swResp (z : ℝ) : ℕ → ℝ | 0 => 0 | j+1 => 1/(z-swResp z j)
noncomputable def swZ (B : ℕ) : ℝ := if B=2 then 523/250 else if B=3 then 5267/2500 else 423/200
noncomputable def swRoot (z : ℝ) := (z-Real.sqrt (z^2-4))/2
def swAmp (j : ℕ) : ℕ := 2^(j+1)-2
noncomputable def swKernel (L i j : ℕ) : ℝ := let q : ℝ := 1/Real.sqrt 2; let d := swCirc L i j; (q^d+q^(L-d))/(1-q^L)
theorem swColorMono {n a b : ℕ} (G : SimpleGraph (Fin n)) (h : HasProperColoring G a) (hab : a ≤ b) : HasProperColoring G b := by
  obtain ⟨f,hf⟩ := h
  exact ⟨fun v => (f v).castLE hab, fun u v huv he => hf u v huv (Fin.ext (congrArg (fun x : Fin b => x.val) he))⟩
