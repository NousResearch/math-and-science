import Mathlib
namespace AlmostAllDetFactorL12
def DirichletLNonvanishingRightOfHalf : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
    1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0
def DirichletLZerosOnLine : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
    0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2
inductive TapeSym where
  | blank | zero | one
  deriving DecidableEq, Repr
inductive Dir where
  | L | S | R
  deriving DecidableEq, Repr
def Dir.delta : Dir → ℤ
  | .L => -1
  | .S => 0
  | .R => 1
def binEncode : ℕ → List Bool
  | 0 => []
  | n + 1 => ((n + 1) % 2 == 1) :: binEncode ((n + 1) / 2)
def binDecode : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * binDecode bs
structure MultiTapeTM where
  k : ℕ
  hk : 0 < k
  q : ℕ
  hq : 0 < q
  step : Fin q → (Fin k → TapeSym) → Option (Fin q × (Fin k → TapeSym × Dir))
structure Config (M : MultiTapeTM) where
  state : Fin M.q
  tapes : Fin M.k → ℤ → TapeSym
  heads : Fin M.k → ℤ
def initTape0 (N : ℕ) : ℤ → TapeSym :=
  let bits := binEncode N
  fun pos =>
    if h : 0 ≤ pos ∧ pos.toNat < bits.length then
      if bits[pos.toNat]'(h.2) then .one else .zero
    else .blank
def MultiTapeTM.initConfig (M : MultiTapeTM) (N : ℕ) : Config M where
  state := ⟨0, M.hq⟩
  tapes := fun i => if i.val = 0 then initTape0 N else fun _ => .blank
  heads := fun _ => 0
def MultiTapeTM.stepCfg (M : MultiTapeTM) (c : Config M) : Option (Config M) :=
  match M.step c.state (fun i => c.tapes i (c.heads i)) with
  | none => none
  | some (q', act) =>
      some
        { state := q'
          tapes := fun i pos =>
            if pos = c.heads i then (act i).1 else c.tapes i pos
          heads := fun i => c.heads i + (act i).2.delta }
def MultiTapeTM.runFor (M : MultiTapeTM) : ℕ → Config M → Config M ⊕ Config M
  | 0, c => Sum.inl c
  | t + 1, c =>
      match M.stepCfg c with
      | none => Sum.inr c
      | some c' => M.runFor t c'
def readBitsFrom (tape : ℤ → TapeSym) (start : ℕ) : ℕ → List Bool
  | 0 => []
  | fuel + 1 =>
      match tape (start : ℤ) with
      | .blank => []
      | .zero => false :: readBitsFrom tape (start + 1) fuel
      | .one => true :: readBitsFrom tape (start + 1) fuel
def MultiTapeTM.outputsIn (M : MultiTapeTM) (N d t : ℕ) : Prop :=
  match M.runFor t (M.initConfig N) with
  | Sum.inl _ => False
  | Sum.inr c =>
    let tape0 := c.tapes ⟨0, M.hk⟩
    binDecode (readBitsFrom tape0 0 (t + (binEncode N).length + 1)) = d
def MultiTapeTM.runsSafelyIn (M : MultiTapeTM) (N t : ℕ) : Prop :=
  ∃ d : ℕ, M.outputsIn N d t ∧ (d = 0 ∨ (1 < d ∧ d < N ∧ d ∣ N))
def MultiTapeTM.splitsIn (M : MultiTapeTM) (N t : ℕ) : Prop :=
  ∃ d : ℕ, M.outputsIn N d t ∧ 1 < d ∧ d < N ∧ d ∣ N
noncomputable def L_subexp (N : ℕ) (α c : ℝ) : ℝ :=
  Real.exp (c * (Real.log (N : ℝ)) ^ α * (Real.log (Real.log (N : ℝ))) ^ (1 - α))
noncomputable def MultiTapeTM.exceptionCount (M : MultiTapeTM) (C c : ℝ) (X : ℕ) : ℕ :=
  letI := Classical.decPred (fun N : ℕ =>
    4 ≤ N ∧ ¬ Nat.Prime N ∧ ¬ M.splitsIn N (Nat.floor (C * L_subexp N (1 / 2) c)))
  ((Finset.Ico (X / 2) X).filter (fun N =>
    4 ≤ N ∧ ¬ Nat.Prime N ∧ ¬ M.splitsIn N (Nat.floor (C * L_subexp N (1 / 2) c)))).card
end AlmostAllDetFactorL12
