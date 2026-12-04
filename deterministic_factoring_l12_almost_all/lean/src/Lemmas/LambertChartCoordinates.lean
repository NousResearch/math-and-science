import Lemmas.LambertShear
open PowerSeries
namespace V7.Lambert
noncomputable section
abbrev U : PowerSeries H := C (hT 1-1)
def diagonal (A:PowerSeries ℂ) : PowerSeries (PowerSeries ℂ) := rescale X (map C A)
theorem diagonal_sym (A:PowerSeries ℂ) : transposePS ℂ (diagonal A) = diagonal A := by
  apply PowerSeries.ext; intro i; apply PowerSeries.ext; intro j
  simp only [coefTr,diagonal,coeff_rescale,coeff_map,coeff_mul_C,coeff_X_pow]
  by_cases h : i=j <;> simp [h,eq_comm]
theorem diagonal_shear (A:PowerSeries ℂ) : shear (map LaurentPolynomial.C A)=map incl (diagonal A) := by
  apply PowerSeries.ext; intro n
  simp only [diagonal,shear,RingHom.comp_apply,coeff_rescale,coeff_map,atH_C,map_mul,map_pow,incl,HahnSeries.ofPowerSeries_X,HahnSeries.ofPowerSeries_C,hT]
private theorem shearZ : shear (C ((LaurentPolynomial.T 1 : L)-1))=U := by
  apply PowerSeries.ext; intro n
  simp only [shear,RingHom.comp_apply,coeff_rescale,coeff_map,coeff_C,U]
  by_cases h : n=0 <;> simp [h,atH_T]
private theorem Une : U≠0 := by
  intro h; have h' := congrArg (coeff 0) h
  simp only [U,coeff_C,ite_true,map_zero] at h'
  have t := congrArg (fun p:H => p.coeff 1) (sub_eq_zero.mp h')
  simp [hT] at t
private theorem ls : laurNum = C (LaurentPolynomial.T 1-1)^6*mk laurQuot := by apply PowerSeries.ext; intro n; rw [← map_pow,coeff_C_mul,coeff_mk,laurQuot_spec]
theorem discOfChartCoordinates (F D : PowerSeries (PowerSeries ℂ)) (hF : transposePS ℂ F = F) (hD : transposePS ℂ D = -D) (hS : shear (mk ltS) = U^2*map incl F) (hE : shear (mk ltD) = U^3*map incl D) : disc (1/12:ℂ)=0 := by
  let A := diagonal (aa (1/12:ℂ)); let B := diagonal (bb (1/12:ℂ))
  let G := D^2-4*(F^3+A*F+B)
  apply zeroOfSymmetricChart G
  · simp only [G,map_sub,map_pow,map_mul,map_add,map_ofNat,hF,hD,A,B,diagonal_sym]; ring
  · apply mul_left_cancel₀ (pow_ne_zero 6 Une)
    have e := congrArg shear ls
    rw [map_mul,map_pow,shearZ] at e
    rw [← e]
    unfold laurNum
    have hz := shearZ
    generalize h : (C (LaurentPolynomial.T 1-1) : PowerSeries L) = Z at hz ⊢
    simp only [map_sub,map_pow,map_mul,map_add,map_ofNat,hz,diagonal_shear,hS,hE,G,A,B]; ring
end
end V7.Lambert
