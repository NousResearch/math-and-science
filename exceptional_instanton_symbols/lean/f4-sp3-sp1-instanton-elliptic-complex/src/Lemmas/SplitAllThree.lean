import Lemmas.SplitThreeCert
namespace F4Sp3Sp1InstantonComplex
theorem split_all_three : Module.finrank ℂ C3a = 644 := by
  rw [z_rows_spec.1]
  exact sparse_echelon_sound three_generator_cert
end F4Sp3Sp1InstantonComplex
