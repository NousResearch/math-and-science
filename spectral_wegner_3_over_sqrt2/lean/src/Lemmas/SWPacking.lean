import Lemmas.SWGreen
private theorem ampLow {m : ℕ} (hm : 0 < m) : 2^m ≤ swAmp m := by
  have hh := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ m by omega)
  simp only [pow_one] at hh
  unfold swAmp; rw [pow_succ]; omega
private theorem ampHi {m : ℕ} (hm : 2 ≤ m) : 3*2^m ≤ 2*swAmp m := by
  have h' : 4 ≤ 2^m := Nat.pow_le_pow_right (by decide : 0 < 2) hm
  unfold swAmp; rw [pow_succ]; omega
private theorem sep {m n d : ℕ} (hm : 0 < m) (hn : 0 < n) (hh : swAmp m * swAmp n < 2^d) : m+n+1+(if 2 ≤ min m n then 1 else 0) ≤ d := by
  have basic := Nat.mul_le_mul (ampLow hm) (ampLow hn)
  rw [← pow_add] at basic
  have strict : m+n < d := by by_contra! h; have := Nat.pow_le_pow_right (by decide : 0 < 2) h; omega
  split_ifs with h
  · have hs := Nat.mul_le_mul (ampHi (m:=m) (by omega)) (ampHi (m:=n) (by omega))
    have hs' : 2 * 2^(m+n) ≤ swAmp m * swAmp n := by rw [pow_add]; nlinarith only [hs]
    by_contra! hbad
    have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) (show d ≤ m+n+1 by omega)
    rw [pow_succ] at hpow
    omega
  · omega
private theorem sDiag {m L : ℕ} (q : ℝ) (hm : 0 < m) (hq : 0 < q) (hq1 : q < 1) (hq2 : q^2=1/2) (hL : 0 < L) (hh : (1+q^L)/(1-q^L) ≤ 1 + 1/(swAmp m : ℝ)) : 2*m < L := by
  have h := ampLow hm
  have hp : (0:ℝ) < swAmp m := by exact_mod_cast (show 0 < swAmp m by have := Nat.one_le_two_pow (n:=m); omega)
  have den : 0 < 1-q^L := sub_pos.mpr (pow_lt_one₀ hq.le hq1 (by omega))
  rw [div_le_iff₀ den] at hh
  have heb : 1/(swAmp m : ℝ)*(swAmp m : ℝ) = 1 := by field_simp
  have hh' := mul_le_mul_of_nonneg_right hh hp.le
  have zpos := pow_pos hq L
  have main : (swAmp m : ℝ)*q^L < 1 := by nlinarith only [hh',heb,congrArg (fun x : ℝ => x*q^L) heb,zpos,mul_pos hp zpos]
  by_contra! hc
  have hpow := pow_le_pow_of_le_one hq.le hq1.le hc
  rw [pow_mul,hq2,one_div_pow] at hpow
  have hb : (0:ℝ)<2^m := by positivity
  rw [div_le_iff₀ hb] at hpow
  have ha : (2:ℝ)^m ≤ (swAmp m:ℝ) := by exact_mod_cast h
  nlinarith only [hpow,mul_le_mul_of_nonneg_right ha zpos.le,main]
private theorem scalar {A B z K D : ℝ} (hA : 0<A) (hB : 0<B) (hz : 0<z) (hK : z < K) (hD : 1 < D) (hh : D*1*1+K*(B*z)*1+K*1*(B*z)+D*(B*z)*(B*z) ≤ (1+1/A)*1^2 + (1+1/B)*(B*z)^2) : A*B*z^2 < 1 := by
  have e1 : 1/A*A=1 := by field_simp
  have e2 : (1/B)*(B*z)^2 = B*z^2 := by field_simp
  have hk := mul_lt_mul_of_pos_right hK (mul_pos hB hz)
  have hd := mul_lt_mul_of_pos_right hD (sq_pos_of_pos (mul_pos hB hz))
  have hh' : B*z^2 < 1/A := by nlinarith only [hk,hd,hD,hh,e2]
  have hh'' := mul_lt_mul_of_pos_right hh' hA
  nlinarith only [hh'',e1]
theorem swPacking {n L : ℕ} {G : SimpleGraph (Fin n)} {h : Fin L → ℕ} (M : SWModel G L h) (r : ℝ) (hr : r ≤ 3/Real.sqrt 2) (hs : SpectralWegner3Sqrt2.SpectralRadiusLe G r) : swPacked L h := by
  classical
  let q : ℝ := 1/Real.sqrt 2
  have hq : 0 < q := by dsimp [q]; positivity
  have hq2 : q^2=1/2 := by dsimp [q]; field_simp; nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have hq1 : q < 1 := by nlinarith
  have hL := M.three
  let K (i j : Fin L) := swKernel L i.val j.val
  let A (i : Fin L) : ℝ := swAmp (h i)
  let D (i : Fin L) := 1+1/A i
  have hs' : SpectralWegner3Sqrt2.SpectralRadiusLe G (3/Real.sqrt 2) := fun x => (hs x).trans (mul_le_mul_of_nonneg_right hr (by positivity))
  have diag (i : Fin L) : K i i = (1+q^L)/(1-q^L) := by simp [K,swKernel,swCirc,q]
  have den : 0 < 1-q^L := sub_pos.mpr (pow_lt_one₀ hq.le hq1 (by omega))
  have diag1 (i : Fin L) : 1 < K i i := by rw [diag,lt_div_iff₀ den]; linarith [pow_pos hq L]
  have lower (i j : Fin L) : q^(swCirc L i.val j.val) < K i j := by
    change _ < (_ + _)/(1-q^L)
    rw [lt_div_iff₀ den]; change q^_*(1-q^L)<q^_+q^_
    nlinarith only [pow_pos hq (L-swCirc L i.val j.val),mul_pos (pow_pos hq (swCirc L i.val j.val)) (pow_pos hq L)]
  have sym (i j : Fin L) : K j i=K i j := by simp [K,swKernel,swCirc,Nat.add_comm]
  constructor
  · intro i
    by_cases hz : h i=0
    · omega
    let x := fun v : Fin L => if v=i then (1:ℝ) else 0
    have g := swGreen M hs' x (fun v hv => by
      have hv' : v≠i := by rintro rfl; contradiction
      simp [x,hv'])
    change (∑ u,∑ v,K u v*x u*x v) ≤ ∑ u,D u*(x u)^2 at g
    simp [x,mul_ite,ite_pow] at g
    rw [diag] at g
    exact sDiag q (by omega) hq hq1 hq2 (by omega) g
  · intro i j hij hi hj
    let d := swCirc L i.val j.val
    let z := q^d
    have hhA (v : Fin L) (hv : 0 < h v) : 0 < A v := by dsimp [A]; exact_mod_cast (show 0 < swAmp (h v) from (pow_pos (by decide : 0<2) _).trans_le (ampLow hv))
    let t := A j*z
    let x := fun v : Fin L => (if v=i then (1:ℝ) else 0)+(if v=j then t else 0)
    have g := swGreen M hs' x (fun v hv => by
      have hv1 : v≠i := by rintro rfl; omega
      have hv2 : v≠j := by rintro rfl; omega
      simp [x,hv1,hv2])
    change (∑ u,∑ v,K u v*x u*x v) ≤ ∑ u,D u*(x u)^2 at g
    have e1 : (∑ u,∑ v,K u v*x u*x v)=K i i*1*1+K j i*t*1+K i j*1*t+K j j*t*t := by simp [x,mul_add,mul_ite,add_mul,ite_mul,Finset.sum_add_distrib]; ring
    have e2 : (∑ u,D u*(x u)^2)=D i*1^2+D j*t^2 := by simp [x,add_sq,mul_add,mul_ite,ite_mul,Finset.sum_add_distrib,Ne.symm hij,ite_pow]
    rw [e1,e2,sym i j,show K j j = K i i by rw [diag,diag]] at g
    have hfinal := scalar (hhA i hi) (hhA j hj) (pow_pos hq d) (lower i j) (diag1 i) g
    have ez : z^2=1/(2:ℝ)^d := by dsimp only [z]; rw [← pow_mul',pow_mul,hq2,one_div_pow]
    change A i*A j*z^2 < 1 at hfinal
    rw [ez,← mul_div_assoc, mul_one,div_lt_iff₀ (by positivity),one_mul] at hfinal
    apply sep hi hj
    change (swAmp (h i):ℝ)*(swAmp (h j):ℝ) < (2:ℝ)^d at hfinal
    exact_mod_cast hfinal
