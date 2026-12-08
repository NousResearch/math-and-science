import Lemmas.PackedHighFull242
import Lemmas.PackedHighFull346
import Lemmas.PackedHighDeleted241
import Lemmas.PackedHighDeleted237
import Lemmas.PackedHighDeleted220
import Lemmas.PackedHighDeleted345
import Lemmas.PackedHighDeleted324
namespace E7Spin12Sp1InstantonComplex.PackedFour
theorem high_ranks :
  Module.finrank ℂ (qBlock false (repWt false [0,0,0,0,0,0,2])) = 346 ∧
  Module.finrank ℂ (qBlock false (repWt false [0,0,0,0,2,2,0])) = 242 ∧
  Module.finrank ℂ (qBlock true (repWt true [-2,-2,0,0,0,0,0])) = 241 ∧
  Module.finrank ℂ (qBlock true (repWt true [-2,0,0,0,0,2,0])) = 237 ∧
  Module.finrank ℂ (qBlock true (repWt true [0,0,0,0,2,2,0])) = 220 ∧
  Module.finrank ℂ (qBlock true (repWt true [0,0,0,0,0,0,-2])) = 345 ∧
  Module.finrank ℂ (qBlock true (repWt true [0,0,0,0,0,0,2])) = 324 :=
  ⟨high_full_346,high_full_242,high_deleted_241,high_deleted_237,high_deleted_220,high_deleted_345,high_deleted_324⟩
end E7Spin12Sp1InstantonComplex.PackedFour
