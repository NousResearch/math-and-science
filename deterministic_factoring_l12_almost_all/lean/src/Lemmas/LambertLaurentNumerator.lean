import Lemmas.LambertLaurentCoordinates
open PowerSeries
namespace V7.Lambert
noncomputable section
variable {R : Type*} [CommSemiring R]
def transposePS (R : Type*) [CommSemiring R] : PowerSeries (PowerSeries R) →+* PowerSeries (PowerSeries R) where
  toFun p := mk fun i => mk fun j => coeff i (coeff j p)
  map_zero' := by apply PowerSeries.ext; intro i; apply PowerSeries.ext; intro j; simp
  map_one' := by apply PowerSeries.ext; intro i; apply PowerSeries.ext; intro j; simp only [coeff_mk,coeff_one]; split_ifs <;> simp_all [coeff_one]
  map_add' p q := by apply PowerSeries.ext; intro i; apply PowerSeries.ext; intro j; simp
  map_mul' p q := by apply PowerSeries.ext; intro i; apply PowerSeries.ext; intro j; simp only [coeff_mul,coeff_mk,map_sum]; rw [Finset.sum_comm]
theorem coefTr (p : PowerSeries (PowerSeries R)) (i j : ℕ) : coeff i (coeff j (transposePS R p)) = coeff j (coeff i p) := by simp [transposePS]
private theorem swapC (p : PowerSeries R) : transposePS R (C p)=map C p := by
  apply PowerSeries.ext; intro i; apply PowerSeries.ext; intro j; simp only [coefTr,coeff_C,coeff_map]; by_cases h : j=0 <;> simp [h]
private theorem swapX : transposePS R X = C X := by
  apply PowerSeries.ext; intro i; apply PowerSeries.ext; intro j; simp only [coefTr,coeff_X,coeff_C]; split_ifs <;> simp_all [coeff_one,coeff_X]
private theorem swapD (p : PowerSeries (PowerSeries R)) (n:ℕ) : coeff n (transposePS R (derivative p)) = derivative (coeff n (transposePS R p)) := by
  apply PowerSeries.ext; intro m; simp only [coefTr,coeff_derivative]; rw [show (m:PowerSeries R)+1=C ((m:R)+1) by simp, coeff_mul_C]
private abbrev z : L := LaurentPolynomial.T 1 - 1
private abbrev lc := LaurentPolynomial.C (R:=ℂ)
def laurNum : PowerSeries L := (mk ltD)^2 - 4*((mk ltS)^3 +map lc (aa (1/12))*C z^4*(mk ltS) + map lc (bb (1/12))*C z^6)
private lemma atConst (a:ℂ) : atUnit ℂ (lc a)=C a := LaurentPolynomial.eval₂_C _ _ _
private lemma atZ : atUnit ℂ z = X := by simp [atUnit,z,LaurentPolynomial.eval₂_T,torusUnit]
private lemma atP (A : PowerSeries ℂ) : map (atUnit ℂ) (map lc A)=map C A := by apply PowerSeries.ext; intro n; simp only [coeff_map,atConst]
private lemma trS (n:ℕ) : coeff n (transposePS ℂ (tt (1/12:ℂ))) = slice (1/12) n := by apply PowerSeries.ext; intro i; simp [coefTr,tt]
private lemma trD (T : PowerSeries (PowerSeries ℂ)) (n:ℕ) : coeff n (transposePS ℂ ((1+X)*(X*derivative T-2*T))) = (1+X)*(X*derivative (coeff n (transposePS ℂ T))-2*coeff n (transposePS ℂ T)) := by
  simp only [map_mul,map_add,map_sub,swapX,map_one,map_ofNat]
  rw [← map_one (C : PowerSeries ℂ →+* _), ← map_add, ← map_ofNat (C : PowerSeries ℂ →+* _) 2]
  simp only [coeff_C_mul,map_sub,swapD]
theorem laurNum_expansion : map (atUnit ℂ) laurNum = transposePS ℂ (disc (1/12:ℂ)) := by
  have eS : map (atUnit ℂ) (mk ltS)=transposePS ℂ (tt (1/12:ℂ)) := by apply PowerSeries.ext; intro n; rw [coeff_map,coeff_mk,trS,atS]
  have eD : map (atUnit ℂ) (mk ltD) = transposePS ℂ ((1+X)*(X*derivative (tt (1/12:ℂ))-2*tt (1/12:ℂ))) := by apply PowerSeries.ext; intro n; rw [coeff_map,coeff_mk,trD,trS,atD]
  have hZ : map (atUnit ℂ) (C z) = C X := by rw [map_C,atZ]
  change map (atUnit ℂ) (C (LaurentPolynomial.T 1-1))=C X at hZ
  rw [map_sub,map_one,map_sub,map_one] at hZ
  simp only [laurNum,disc,map_sub,map_mul,map_add,map_one,map_ofNat,map_pow,atP,swapC,swapX,eS,eD,hZ]
theorem laurNum_pole_free (n:ℕ) : (LaurentPolynomial.T 1-1)^7 ∣ coeff n laurNum := by
  apply laurentPoleRemoval _ 7 (torusUnit ℂ) rfl
  change X^7 ∣ atUnit ℂ (coeff n laurNum)
  rw [← coeff_map,laurNum_expansion]
  apply X_pow_dvd_iff.mpr; intro m hm; rw [coefTr, X_pow_dvd_iff.mp discPrincipalPart m hm,map_zero]
end
end V7.Lambert
