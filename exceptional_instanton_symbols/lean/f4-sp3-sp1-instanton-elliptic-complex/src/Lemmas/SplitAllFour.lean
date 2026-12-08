import Lemmas.SplitFourCert
namespace F4Sp3Sp1InstantonComplex
theorem split_all_four : Module.finrank ℂ C4a = 8036 := by
  rw [z_rows_spec.2]
  exact sparse_echelon_sound four_generator_cert
end F4Sp3Sp1InstantonComplex
