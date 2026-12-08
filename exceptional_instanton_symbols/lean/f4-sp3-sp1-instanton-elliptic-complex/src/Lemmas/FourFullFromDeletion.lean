import Lemmas.FourSyzygyUpper
import Lemmas.SplitFourFullRun
import Lemmas.RestrictedThree
namespace F4Sp3Sp1InstantonComplex.FourFull
open FourElim ZRows
theorem cert_from_one (d : Fin 28) (lo : 7416 ≤ Module.finrank ℂ (C4a.map (erase d))) : Certificate zFour 8036 := by
  have hn := deletion_successor_bound d C3a C4a (le_iSup (fun x => C3a.map (cwedge x)) (Pi.single d 1))
  rw [restricted_three] at hn
  have hlow : 8036 ≤ Module.finrank ℂ C4a := (show 8036 = 7416+620 from rfl) ▸ (le_trans (Nat.add_le_add_right lo 620) hn)
  have eqd := Nat.le_antisymm quartic_syzygy_upper hlow
  have H := full_run_certificate
  have hr := sparse_echelon_sound H
  have hs : C4a = spanC zFour := z_rows_spec.2
  rw [←hs,eqd] at hr; rw [hr]; exact H
end F4Sp3Sp1InstantonComplex.FourFull
