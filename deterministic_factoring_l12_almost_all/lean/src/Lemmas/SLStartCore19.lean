import Lemmas.SLWidthABI

namespace V7.SL.Trial.Width19
set_option maxRecDepth 8000
set_option maxHeartbeats 1500000

/-- The guarded preliminary checks preserve the reduced curve data and the row controls. -/
theorem startCore19 (L : ℕ) (v : Mem) (hN : 0 < v 0) (hn : (v 0).size ≤ L)
    (ha : (v 4).size ≤ L) :
    let t := preCode.eval (start.eval v)
    Core L t ∧ t 2 = v 2 ∧ t 8 = 3 ∧ t 9 = v 1 - 2 := by
  let w := start.eval v
  have pf (i : R) (h : avoids i preCode = true) : preCode.eval w i = w i :=
    avoidsFrame preCode h w
  have sf (i : R) (h : avoids i start = true) : w i = v i := avoidsFrame start h v
  change Core L (preCode.eval w) ∧ preCode.eval w 2 = v 2 ∧
    preCode.eval w 8 = 3 ∧ preCode.eval w 9 = v 1 - 2
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  all_goals simp (disch := decide) only [pf, sf]
  · exact hN
  · exact hn
  · exact ha
  all_goals dsimp only [w]; unfold start; trialCalc
  all_goals exact modWidth hN hn _

end V7.SL.Trial.Width19
