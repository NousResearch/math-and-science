import Lemmas.FrozenDefinitions
import Mathlib
open scoped Classical
open SpectralTuranIcosahedron
noncomputable section
abbrev IcoGraphs := (n : ℕ) → SimpleGraph (Fin n)
abbrev IcoCuts := (n : ℕ) → Fin n → Fin 3
def icoEv (P : ℕ → Prop) := ∃ N : ℕ, ∀ n ≥ N, P n
def icoRad {n : ℕ} (G : SimpleGraph (Fin n)) : ℝ := sSup {r : ℝ | ∃ x : Fin n → ℝ, normSq x = 1 ∧ quadForm G x = r}
def icoFree {n : ℕ} (G : SimpleGraph (Fin n)) := ¬ ContainsIcosahedron G
def icoBest {n : ℕ} (G : SimpleGraph (Fin n)) := icoFree G ∧ ∀ H : SimpleGraph (Fin n), icoFree H → icoRad H ≤ icoRad G
def icoPart {n k : ℕ} (c : Fin n → Fin k) (i : Fin k) := Finset.univ.filter (fun v => c v = i)
def icoDeg {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) : ℝ := ((Finset.univ.filter (fun w => G.Adj v w)).card : ℝ)
def icoInt {n : ℕ} (G : SimpleGraph (Fin n)) (c : Fin n → Fin 3) (S : Finset (Fin n)) : ℝ := (∑ v ∈ S, ((S.filter (fun w => c w = c v ∧ G.Adj v w)).card : ℝ)) / 2
def icoHole {n : ℕ} (G : SimpleGraph (Fin n)) (c : Fin n → Fin 3) : ℝ := (∑ v, ((Finset.univ.filter (fun w => c w ≠ c v ∧ ¬ G.Adj v w)).card : ℝ)) / 2
def icoEdDeg {n : ℕ} (G : SimpleGraph (Fin n)) (c : Fin n → Fin 3) (v : Fin n) : ℝ := ((Finset.univ.filter (fun w => (c w = c v ∧ G.Adj v w) ∨ (c w ≠ c v ∧ ¬ G.Adj v w))).card : ℝ)
def icoSigned {n : ℕ} (G : SimpleGraph (Fin n)) (c : Fin n → Fin 3) (v : Fin n) : ℝ := icoDeg G v - ((n : ℝ) - (icoPart c (c v)).card)
def icoU {n : ℕ} (G : SimpleGraph (Fin n)) (c : Fin n → Fin 3) (v : Fin n) : ℝ := 3 * icoSigned G c v / n
def icoBalanced (c : IcoCuts) := ∀ ε : ℝ, 0 < ε → icoEv (fun n => ∀ i, |((icoPart (c n) i).card : ℝ) - (n:ℝ) / 3| ≤ ε * n)
def icoCoarse (G : IcoGraphs) (c : IcoCuts) := ∀ ε : ℝ, 0 < ε → icoEv (fun n => icoInt (G n) (c n) Finset.univ + icoHole (G n) (c n) ≤ ε * (n:ℝ) ^ 2)
def icoMaxCut (G : IcoGraphs) (c : IcoCuts) := ∀ n (d : Fin n → Fin 3), icoInt (G n) (c n) Finset.univ ≤ icoInt (G n) d Finset.univ
def icoLin (G : IcoGraphs) (c : IcoCuts) := ∃ C : ℝ, icoEv (fun n => icoInt (G n) (c n) Finset.univ + icoHole (G n) (c n) ≤ C * n)
def icoMinDeg (G : IcoGraphs) := ∀ ε : ℝ, 0 < ε → icoEv (fun n => ∀ v, (2/3 - ε) * n ≤ icoDeg (G n) v)
def icoVariance (G : IcoGraphs) := ∃ C : ℝ, icoEv (fun n => ∃ x : Fin n → ℝ, (∀ v, 0 ≤ x v) ∧ (∑ v, x v) = n ∧ (∀ v, (∑ w, if (G n).Adj v w then x w else 0) = icoRad (G n) * x v) ∧ (∑ v, (x v - 1)^2) ≤ C)
def icoCap (G : IcoGraphs) (c : IcoCuts) := ∀ K : ℕ, ∀ ε : ℝ, 0 < ε → icoEv (fun n => ∀ S : Finset (Fin n), S.card ≤ K → (∑ v ∈ S, icoU (G n) (c n) v) ≤ 2 + ε)
def icoSharp (G : IcoGraphs) (c : IcoCuts) := ∀ ε : ℝ, 0 < ε → icoEv (fun n => icoInt (G n) (c n) Finset.univ - icoHole (G n) (c n) ≤ (2/3 + ε) * n)
def icoMoment (G : IcoGraphs) (c : IcoCuts) := ∀ ε : ℝ, 0 < ε → icoEv (fun n => 2 - ε ≤ ∑ v, (icoU (G n) (c n) v)^2)
def icoHubs (G : IcoGraphs) := ∀ ε : ℝ, 0 < ε → icoEv (fun n => ∃ a b : Fin n, a ≠ b ∧ (1 - ε) * n ≤ icoDeg (G n) a ∧ (1 - ε) * n ≤ icoDeg (G n) b)
def icoJoin {n : ℕ} (G : SimpleGraph (Fin n)) := ∃ c : Fin n → Fin 5, (∀ a b, G.Adj a b ↔ c a ≠ c b) ∧ ∀ i : Fin 5, i.val < 2 → (icoPart c i).card = 1
theorem icoNormSqNonneg {n : ℕ} (x : Fin n → ℝ) : 0 ≤ SpectralTuranIcosahedron.normSq x := by rw [icoFrozenNormSq]; exact Finset.sum_nonneg fun i _ => sq_nonneg (x i)
