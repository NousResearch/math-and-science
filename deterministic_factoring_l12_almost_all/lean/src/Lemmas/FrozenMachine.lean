import Lemmas.StaticStackSource
import Lemmas.MachineModel

theorem AlmostAllDetFactorL12.haltFuel (M : AlmostAllDetFactorL12.MultiTapeTM) (c d : AlmostAllDetFactorL12.Config M) (s t : ℕ) (h : V7.advances M.stepCfg s c d) (hd : M.stepCfg d = none) (ht : s < t) : M.runFor t c = Sum.inr d := by
  induction s generalizing c t with
  | zero =>
    change c = d at h
    subst c
    cases t with
    | zero => omega
    | succ t => simp [MultiTapeTM.runFor, hd]
  | succ s ih =>
    obtain ⟨c', hstep, hrest⟩ := h
    cases t with
    | zero => omega
    | succ t =>
      simpa only [MultiTapeTM.runFor, hstep] using ih c' t hrest (Nat.lt_of_succ_lt_succ ht)
