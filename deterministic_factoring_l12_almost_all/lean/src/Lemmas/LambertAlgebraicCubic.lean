import Lemmas.LambertChartRows
open PowerSeries
namespace V7.Lambert
noncomputable section
private abbrev h := hT 1
private theorem addT (n d:ℕ) : h^n*hT (d:ℤ)=h^(n+d) := by simp [h,hT,HahnSeries.single_pow,HahnSeries.single_mul_single]
private theorem subT (n d:ℕ) (hd:d≤n) : h^n*hT (-(d:ℤ))=h^(n-d) := by simp [h,hT,HahnSeries.single_pow,HahnSeries.single_mul_single,Nat.cast_sub hd,sub_eq_add_neg]
private theorem plus (n:ℕ) (hn:n≠0) : h^n*atH (ltS n)=(h-1)^2*incl (RF n) ∧ h^n*atH (ltD n)=(h-1)^3*incl (RD n) := by
  have hf : RF n = fp n := PowerSeries.ext (fun i => by simpa only [RF,coeff_mk] using (except n i hn).1.symm)
  have hd : RD n = dp n := PowerSeries.ext (fun i => by simpa only [RD,coeff_mk] using (except n i hn).2.symm)
  rw [hf,hd]
  have hx : incl X=h := HahnSeries.ofPowerSeries_X
  have hc (a:ℂ) : incl (C a) = HahnSeries.C a := HahnSeries.ofPowerSeries_C _
  simp only [ltS,ltD,hn,ite_false,map_mul,map_sub,map_sum,map_pow,map_one,map_ofNat,map_add,atH_T,atH_C,fp,dp,hx,hc]
  change h^n*((h-1)^2*_) = (h-1)^2*_ ∧ h^n*((h-1)^3*_)=(h-1)^3*_
  constructor <;> rw [mul_left_comm] <;> apply congrArg _ <;> rw [Finset.mul_sum] <;> apply Finset.sum_congr rfl <;> intro d hd
  all_goals have e := subT n d (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.mem_divisors.mp hd).1)
  · linear_combination (HahnSeries.C (d:ℂ))*(addT n d) + (HahnSeries.C (d:ℂ))*e
  · linear_combination (HahnSeries.C (d:ℂ))^2*(addT n d) - (HahnSeries.C (d:ℂ))^2*e
private theorem baseRows : (X-1)^2*RF 0 = X+C (1/12 : ℂ)*(X-1)^2 ∧ (X-1)^3*RD 0 = -X*(X+1) := by
  have hF : RF 0 = C (1/12:ℂ)+mk (fun n => (n:ℂ)) := by apply PowerSeries.ext; intro n; by_cases e:n=0 <;> simp [RF,rowF,e,coeff_C]
  have hD : RD 0 = mk (fun n => (n:ℂ)^2) := by apply PowerSeries.ext; intro n; by_cases e:n=0 <;> simp [RD,rowF,e,pow_two]
  let a := mk (fun n => (n:ℂ)); let b := mk (fun n => (n:ℂ)^2)
  have a2 : (X-1)^2*a = X := by
    rw [show (X-1)^2*a = X^2*a - C (2:ℂ)*(X^1*a) + a by simp [map_ofNat]; ring]
    apply PowerSeries.ext; intro n; rcases n with _|n <;> try rcases n with _|n
    all_goals simp [coeff_X_pow_mul',coeff_X,a,coeff_mk,map_ofNat] <;> ring
  have a3 : (X-1)^3*b = -X*(X+1) := by
    rw [show (X-1)^3*b = X^3*b-C (3:ℂ)*(X^2*b)+C (3:ℂ)*(X^1*b)-b by simp [map_ofNat]; ring,show (-X*(X+1) : PowerSeries ℂ) = -X^2-X by ring]
    apply PowerSeries.ext; intro n; rcases n with _|n <;> try rcases n with _|n <;> try rcases n with _|n
    all_goals simp [coeff_X_pow_mul',coeff_X_pow,coeff_X,b,coeff_mk,map_ofNat] <;> ring
  rw [hF,hD]; change (X-1)^2*(C (1/12:ℂ)+a) = _ ∧ (X-1)^3*b = _; rw [mul_add,a2,a3]; constructor <;> ring
private theorem rows (n:ℕ) : h^n*atH (ltS n)=(h-1)^2*incl (RF n) ∧ h^n*atH (ltD n)=(h-1)^3*incl (RD n) := by
  by_cases hn : n=0
  · subst n; constructor
    · simpa only [ltS,ite_true,map_add,map_mul,map_pow,map_sub,map_one,atH_T,atH_C,incl,HahnSeries.ofPowerSeries_X,HahnSeries.ofPowerSeries_C,h,hT,pow_zero,one_mul] using congrArg incl baseRows.1.symm
    · simpa only [ltD,ite_true,map_neg,map_add,map_mul,map_pow,map_sub,map_one,atH_T,incl,HahnSeries.ofPowerSeries_X,h,hT,pow_zero,one_mul] using congrArg incl baseRows.2.symm
  · exact plus n hn

theorem algebraicCubic : disc (1/12:ℂ)=0 := by
  apply discOfChartCoordinates (mk RF) (mk RD)
  · apply PowerSeries.ext; intro i; apply PowerSeries.ext; intro j; simp only [coefTr,coeff_mk,RF]; exact rowSwap i j
  · apply PowerSeries.ext; intro i; apply PowerSeries.ext; intro j; simp only [coefTr,coeff_mk,RD,map_neg]; rw [rowSwap j i]; ring
  · apply PowerSeries.ext; intro n; simpa only [shear,RingHom.comp_apply,coeff_rescale,coeff_map,coeff_mk,U,← map_pow,coeff_C_mul] using (rows n).1
  · apply PowerSeries.ext; intro n; simpa only [shear,RingHom.comp_apply,coeff_rescale,coeff_map,coeff_mk,U,← map_pow,coeff_C_mul] using (rows n).2
end
end V7.Lambert
