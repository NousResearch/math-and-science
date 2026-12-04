import Lemmas.SLCurveBounds
import Lemmas.SLTrialLoops
namespace V7.SL.Trial.Width19
structure Core (L : ℕ) (v : Mem) : Prop where
  pos : 0 < v 0
  n : (v 0).size ≤ L
  a : (v 4).size ≤ L
  b : (v 20).size ≤ L
  x : (v 24).size ≤ L
  y : (v 25).size ≤ L
def CurveCert (L W : ℕ) := ∀ v : Mem, Core L v → (v 21).size ≤ L → (v 22).size ≤ L → writes W curveCode v ∧ Core L (curveCode.eval v)
def TickCert (L W : ℕ) := ∀ v : Mem, Core L v → (v 21).size ≤ L → (v 22).size ≤ L → (v 8).size ≤ L → v 10 ≤ L → writes W bitTick v ∧ Core L (bitTick.eval v)
def ScalarCert (L W : ℕ) := ∀ v : Mem, Core L v → (v 8).size ≤ L → writes W scalar v ∧ Core L (scalar.eval v)
theorem repeatInv {I : Mem → Prop} (p : Cmd) (W : ℕ) (v : Mem) (m : ℕ) (base : I v) (step : ∀ i < m, I (p.eval^[i] v) → writes W p (p.eval^[i] v) ∧ I (p.eval^[i+1] v)) : (∀ i < m, writes W p (p.eval^[i] v)) ∧ I (p.eval^[m] v) := by
  have run (j : ℕ) (hj : j ≤ m) : I (p.eval^[j] v) := by
    induction j with
    | zero => exact base
    | succ j ih => exact (step j (by omega) (ih (by omega))).2
  exact ⟨fun i hi => (step i hi (run i hi.le)).1, run _ le_rfl⟩
end V7.SL.Trial.Width19
