import Lemmas.CubicExterior
namespace E7Spin12Sp1InstantonComplex.CubicCert
theorem cubic_span : C3a = Submodule.span ℂ (Set.range (fun p t => (val (row3 p) t : ℂ))) := by
  rw [C3a,C2a,succ_rows]; simp_rw [show splitForm = fun g t => (z2 g t : ℂ) from rfl,zWedge_spec,row3_spec]; rfl
end E7Spin12Sp1InstantonComplex.CubicCert
