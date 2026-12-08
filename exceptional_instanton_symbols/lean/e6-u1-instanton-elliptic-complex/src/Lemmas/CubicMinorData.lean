import Lemmas.CubicIntegerTriples
namespace E6InstantonComplex
/-- The outstanding certificate involves only frozen integer entries and arithmetic modulo three. -/
def CubicMinorData : Prop := ∃ (row : RCColumn → IncTuple 3) (B : Matrix RCColumn RCColumn (ZMod 3)), B * (Int.castRingHom (ZMod 3)).mapMatrix (fun i j => rcInt3 j (row i)) = 1
theorem reducedCubic_of_data (h : CubicMinorData) : (cubicSynthesis e6Subspace).ker = ⊥ := by
  obtain ⟨row,B,hB⟩ := h
  exact reducedCubic_of_minor _ B hB row (fun i => rowScale (row i)) colScale colScale_ne (fun i j => rcTriple j (row i))
end E6InstantonComplex
