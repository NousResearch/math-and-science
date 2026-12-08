import Lemmas.PackedCentralInputDeleted
import Lemmas.PackedCentralOpDeleted
open private literal from Lemmas.PackedCentralOpDeleted
namespace E7Spin12Sp1InstantonComplex.PackedFour
open Cert
set_option maxRecDepth 10000
set_option maxHeartbeats 0
theorem central_deleted : Module.finrank ℂ (qBlock true (repWt true [0,0,0,0,0,0,0])) = 605 := by
  change Module.finrank ℂ (qBlock true centralW) = 605
  rw [central_space]
  obtain ⟨ls,hl⟩ := central_deleted_replay
  apply opCheck_sound index index_inj _ (ls:=ls)
  rw [←wrs_spec,deletedLit_eq]
  have he : deletedLit = literal := by decide +kernel
  rw [he]; exact hl
end E7Spin12Sp1InstantonComplex.PackedFour
