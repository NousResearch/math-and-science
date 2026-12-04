import Lemmas.StackDivisionGCD
namespace V7.Block.Division
/-- The compiler realizes a multiword call with its two-word store, not merely its first output. -/
theorem compiledWords {k : ℕ} (hk : 0<k) (c : Cmd k) (m o : Mem k) (B : ℕ) (h : Runs c m B o) : let P := program hk c; ∃ s ≤ B, ∃ pc : Fin P.q, advances (stackStep P) s (⟨0,P.hq⟩,m) (pc,o) ∧ stackStep P (pc,o) = none := by
  obtain ⟨s,hs,he⟩ := h
  let P := program hk c
  have run := execLinked (P := P) he (programLinked hk c)
  have heq : lab c (some (entry c)) = (⟨0,P.hq⟩ : Fin P.q) := Fin.ext (labelStart _)
  change advances _ _ (lab c (some (entry c)),m) (lab c none,o) at run
  rw [heq] at run
  refine ⟨s,hs,lab c none,run,?_⟩
  have halt : (program hk c).op (lab c none) = .halt := by simp [program]
  simp [stackStep,halt]
/-- Fixed actual V7 opcode table for DIVMOD, with canonical quotient and remainder and all scratch empty. -/
noncomputable def divProgram := program (by decide : 0<8) divmod
theorem divProgramRuns (n d : ℕ) : ∃ s ≤ 64*(n.size+1)*(d.size+1), ∃ pc : Fin divProgram.q, advances (stackStep divProgram) s (⟨0,divProgram.hq⟩,inputs n d) (pc,outputs (n/d) (n%d)) ∧ stackStep divProgram (pc,outputs (n/d) (n%d)) = none := by
  exact compiledWords (by decide) divmod _ _ _ (divmodRuns n d)
noncomputable def gcdProgram := program (by decide : 0<9) gcdBlock
theorem gcdProgramRuns (n d : ℕ) : ∃ s ≤ 164*(n.size+d.size+1)^3, ∃ pc : Fin gcdProgram.q, advances (stackStep gcdProgram) s (⟨0,gcdProgram.hq⟩,pairMem n d) (pc,pairMem (Nat.gcd n d) 0) ∧ stackStep gcdProgram (pc,pairMem (Nat.gcd n d) 0) = none := by
  exact compiledWords (by decide) gcdBlock _ _ _ (gcdRuns n d)
end V7.Block.Division
