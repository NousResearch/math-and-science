import Lemmas.IcoBase
open scoped Classical
noncomputable section

def icoCliqueRec {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ → Finset (Fin n) → ℕ
  | 0, _ => 1
  | k+1, S => ∑ v ∈ S, icoCliqueRec G k (S.filter (G.Adj v))

def icoMass {n : ℕ} (x : Fin n → ℝ) (S : Finset (Fin n)) : ℝ := ∑ v ∈ S, x v

def icoEdgeMass {n : ℕ} (G : SimpleGraph (Fin n)) (x : Fin n → ℝ) (S : Finset (Fin n)) : ℝ := ∑ v ∈ S, ∑ w ∈ S, if G.Adj v w then x v*x w else 0

def icoWeightClique {n : ℕ} (G : SimpleGraph (Fin n)) (x : Fin n → ℝ) : ℕ → Finset (Fin n) → ℝ
  | 0, _ => 1
  | k+1, S => ∑ v ∈ S, x v * icoWeightClique G x k (S.filter (G.Adj v))

def icoMonoMass {n r : ℕ} (G : SimpleGraph (Fin n)) (x : Fin n → ℝ) (c : Fin n → Fin r) (S : Finset (Fin n)) : ℝ := ∑ v ∈ S, ∑ w ∈ S, if G.Adj v w ∧ c v = c w then x v*x w else 0

theorem icoCliqueRecTwo {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : (icoCliqueRec G 2 S : ℝ) = icoEdgeMass G (fun _ => 1) S := by
  simp [icoCliqueRec,icoEdgeMass, Finset.sum_boole]
