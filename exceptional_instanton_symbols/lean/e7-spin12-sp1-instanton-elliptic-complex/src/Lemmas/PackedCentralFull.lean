import Lemmas.PackedCentralInputFull
import Lemmas.PackedCentralOpFull
open private literal from Lemmas.PackedCentralOpFull
namespace E7Spin12Sp1InstantonComplex.PackedFour
open Cert
set_option maxRecDepth 10000
set_option maxHeartbeats 0
theorem central_full : Module.finrank ℂ (qBlock false (repWt false [0,0,0,0,0,0,0])) = 627 := by
  change Module.finrank ℂ (qBlock false centralW) = 627
  rw [central_space]
  obtain ⟨ls,hl⟩ := central_full_replay
  apply opCheck_sound index index_inj _ (ls:=ls)
  rw [←wrs_spec,fullLit_eq]
  have he : fullLit = literal := by decide +kernel
  rw [he]; exact hl
end E7Spin12Sp1InstantonComplex.PackedFour
