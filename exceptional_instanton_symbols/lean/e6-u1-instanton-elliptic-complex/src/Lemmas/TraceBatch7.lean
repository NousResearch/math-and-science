import Lemmas.TraceFastReplay
namespace E6InstantonComplex.TraceGr
set_option maxRecDepth 8000
set_option maxHeartbeats 60000000
set_option Elab.async false
theorem batch7 : ∀ i : Fin 8, packTest (xGrid (Fin.ofNat 64 (56+i.val))) = true := by intro i; fin_cases i <;> decide +kernel
end E6InstantonComplex.TraceGr
