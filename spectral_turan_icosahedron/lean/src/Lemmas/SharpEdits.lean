import Lemmas.SharpOfOrdinary
import Lemmas.OrdinaryBudget

theorem icoSharpEdits (G : IcoGraphs) (c : IcoCuts) (hf : ∀ n, icoFree (G n)) (hb : icoBalanced c) (hl : icoLin G c) : icoSharp G c := icoSharpOfOrdinary icoOrdinaryBudget G c hf hb hl
