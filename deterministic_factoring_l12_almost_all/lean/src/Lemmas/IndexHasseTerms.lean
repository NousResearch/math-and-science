import Lemmas.IndexCShape
import Lemmas.WeightFactor
open Polynomial
namespace V7
noncomputable section
set_option maxHeartbeats 1500000
def idxCo (p:ℕ) (j l:ℕ) := ((p-1)/2).choose j * j.choose l
lemma idxHasseTerms {K:Type*} [CommRing K] (p:ℕ) (a b:K) : let m:=(p-1)/2; hasse p a b = ∑ j ∈ Finset.range (m+1), ∑ l ∈ Finset.range (j+1), if p-1=3*l+(j-l) then (idxCo p j l:K)*a^(j-l)*b^(m-j) else 0 := by
  let m := (p-1)/2
  have expn (j l:ℕ) : (((X:Polynomial K)^3)^l * (C a*X)^(j-l) * (j.choose l:Polynomial K) * (C b)^(m-j) * (m.choose j:Polynomial K)).coeff (p-1) = if p-1=3*l+(j-l) then (idxCo p j l:K)*a^(j-l)*b^(m-j) else 0 := by
    rw [show ((X:Polynomial K)^3)^l * (C a*X)^(j-l) * (j.choose l:Polynomial K) * (C b)^(m-j) * (m.choose j:Polynomial K) = C ((idxCo p j l:K)*a^(j-l)*b^(m-j)) * X^(3*l+(j-l)) by simp only [idxCo,map_mul,map_pow,map_natCast,Nat.cast_mul,mul_pow,pow_add,←pow_mul];ring,coeff_C_mul_X_pow]
  unfold hasse
  rw [add_pow];simp_rw [add_pow,Finset.sum_mul,finsetSum_coeff]
  exact Finset.sum_congr rfl (fun j _=>Finset.sum_congr rfl (fun l _=>expn j l))
abbrev idxTerms (p:ℕ) := Σ j:Fin ((p-1)/2+1), Fin (j.val+1)
def idxI {p:ℕ} (t:idxTerms p) := t.1.val - t.2.val
def idxB {p:ℕ} (t:idxTerms p) := (p-1)/2-t.1.val
def idxCt {p:ℕ} (t:idxTerms p) := if p-1=3*t.2.val+idxI t then idxCo p t.1.val t.2.val else 0
lemma idxHasseSum {K:Type*} [CommRing K] (p:ℕ) (a b:K) : hasse p a b = ∑ t:idxTerms p, (idxCt t:K)*a^idxI t*b^idxB t := by
  rw [idxHasseTerms,Fintype.sum_sigma,Finset.sum_range];apply Finset.sum_congr rfl;intro j _;rw [Finset.sum_range];apply Finset.sum_congr rfl;intro l _
  by_cases he : p-1=3*l.val+(j.val-l.val) <;> simp [idxCt,idxI,idxB,he]
lemma idxTermWeight {p:ℕ} [Fact p.Prime] (hp:3<p) (t:idxTerms p) (h:idxCt t ≠ 0) : 4*idxI t+6*idxB t=p-1 := by
  have hcond : p-1=3*t.2.val+idxI t := by by_contra he;simp [idxCt,he] at h
  have hj:=t.1.isLt;have hl:=t.2.isLt
  obtain ⟨d,hd⟩ := (Fact.out:p.Prime).odd_of_ne_two (by omega)
  unfold idxI idxB at *;omega
def idxScalarPolynomial (p:ℕ) : Polynomial (ZMod p) := ∑ t:idxTerms p, ∑ v:idxTerms p, C ((((-48:ZMod p)^3 * 864^2)^p)*(idxCt t:ZMod p)*(idxCt v:ZMod p)) * (C (((-48:ZMod p)^3)⁻¹)*X)^((p+2+idxI t+idxI v)/3) * (C (((864:ZMod p)^2)⁻¹)*(X-1728))^((p+1+idxB t+idxB v)/2)
lemma idxMonomial {K:Type*} [Field K] (a b:K) (hd:disc a b≠0) (h4:(48:K)≠0) (h6:(864:K)≠0) (i j k:ℕ) (hw:4*i+6*j=12*k) : (((-48:K)^3)⁻¹ * jInv a b)^(i/3) * (((864:K)^2)⁻¹*(jInv a b-1728))^(j/2) = a^i*b^j/(disc a b)^k := by
  obtain ⟨hi,hj,hk⟩ := weightFactor i j k hw
  have hA : ((-48:K)^3)⁻¹ * jInv a b=a^3/disc a b := by unfold jInv;field_simp
  have hB : ((864:K)^2)⁻¹ * (jInv a b-1728)=b^2/disc a b := by unfold jInv;field_simp;unfold disc;ring
  rw [hA,hB,div_pow,div_pow,div_mul_div_comm,←pow_mul,←pow_mul,←pow_add,Nat.mul_div_cancel' hi,Nat.mul_div_cancel' hj,hk]
theorem idxScalarPolynomialEval {K:Type*} [Field K] (p:ℕ) [Fact p.Prime] (hp:3<p) (e:ZMod p→+*K) (a b:K) (hd:disc a b≠0) : (idxScalarPolynomial p).eval₂ e (jInv a b) = w a b ^p * g a b * hasse p a b^2 := by
  have h2 : (2:ZMod p)≠0 := by exact_mod_cast (CharP.cast_eq_zero_iff (ZMod p) p 2).not.mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  have h3 : (3:ZMod p)≠0 := by exact_mod_cast (CharP.cast_eq_zero_iff (ZMod p) p 3).not.mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  have e2 : (2:K)≠0 := by simpa only [map_ofNat,map_zero] using e.injective.ne h2
  have e3 : (3:K)≠0 := by simpa only [map_ofNat,map_zero] using e.injective.ne h3
  have h4 : (48:K)≠0 := by convert mul_ne_zero (pow_ne_zero 4 e2) e3 using 1;norm_num
  have h6 : (864:K)≠0 := by convert mul_ne_zero (pow_ne_zero 5 e2) (pow_ne_zero 3 e3) using 1;norm_num
  rw [idxScalarPolynomial,sq (hasse p a b),idxHasseSum,Finset.sum_mul_sum,Finset.mul_sum]
  simp only [eval₂_finsetSum,eval₂_mul,eval₂_pow,eval₂_C,eval₂_X,eval₂_sub,eval₂_ofNat,eval₂_neg,eval₂_natCast,map_mul,map_pow,map_natCast,map_inv₀,map_neg,map_ofNat]
  apply Finset.sum_congr rfl;intro t _;rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro v _
  by_cases ht : idxCt t=0; · simp [ht]
  by_cases hv : idxCt v=0; · simp [hv]
  have wt := idxTermWeight hp t ht;have wv:=idxTermWeight hp v hv
  have hw : 4*(p+2+idxI t+idxI v)+6*(p+1+idxB t+idxB v)=12*(p+1) := by omega
  rw [mul_assoc,idxMonomial a b hd h4 h6 _ _ _ hw]
  unfold w g;rw [div_pow];simp only [pow_add,mul_pow,pow_succ];field_simp
end
end V7
