import Lemmas.IcoBase

set_option maxHeartbeats 4000000 in
theorem icoFrozenFour (a b c d : Fin 12) (h₁ : a < b) (h₂ : b < c) (h₃ : c < d) : SpectralTuranIcosahedron.icosaAdj a b = true ∨ SpectralTuranIcosahedron.icosaAdj a c = true ∨ SpectralTuranIcosahedron.icosaAdj a d = true ∨ SpectralTuranIcosahedron.icosaAdj b c = true ∨ SpectralTuranIcosahedron.icosaAdj b d = true ∨ SpectralTuranIcosahedron.icosaAdj c d = true := by
  revert a b c d
  decide +kernel
