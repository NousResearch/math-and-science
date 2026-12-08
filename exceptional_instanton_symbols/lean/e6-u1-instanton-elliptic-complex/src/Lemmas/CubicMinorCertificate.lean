import Lemmas.CubicLiteralReplay
namespace E6InstantonComplex
/-- The selected integer triple rows have a left inverse modulo three. -/
theorem cubicMinorCertificate : CubicMinorData := by
  obtain ⟨s,w,h⟩ := RCSparse.literalReplay
  exact RCSparse.sound s w RCSparse.pairRow RCSparse.coeff_pair h
end E6InstantonComplex
