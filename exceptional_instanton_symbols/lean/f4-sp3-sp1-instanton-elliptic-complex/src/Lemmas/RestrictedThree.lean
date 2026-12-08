import Lemmas.DeletionBounds
import Lemmas.RestrictedThreeLower
import Lemmas.RestrictedTwo
import Lemmas.SplitAllThree
namespace F4Sp3Sp1InstantonComplex
theorem restricted_three (i : Fin 28) : Module.finrank ℂ (C3a.map (erase i)) = 620 := by
  have h := deletion_successor_bound i C2a C3a (le_iSup (fun x => C2a.map (cwedge x)) (Pi.single i 1))
  rw [restricted_two,split_all_three] at h
  have lo := restricted_three_lower i
  omega
end F4Sp3Sp1InstantonComplex
