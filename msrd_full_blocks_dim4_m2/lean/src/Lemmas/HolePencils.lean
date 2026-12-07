import Lemmas.AffineTriangleAlternatives
import Lemmas.HolePlaneAssembly
open scoped Classical

theorem srPlaneLoad (F K : Type) [Field F] [Fintype F] [Field K] [Fintype K] [Algebra F K] (hd : Module.finrank F K = 2) (hq : 5 < Fintype.card F) (a b : Fˣ → K) (hg : SRgood F K a b) : if Even (Fintype.card F) then (Fintype.card F-2)^2 ≤ 2*SRload a b else (Fintype.card F-1)*(Fintype.card F-3) ≤ 4*SRload a b :=
  srHolePlaneAssembly F K hd hq a b hg (srPlaneDichotomy F K hd hq a b hg) (srOddArc hq)
