import NousLib.BipartitePartialTranspose
open Matrix ComplexOrder NousLib.BipartitePartialTranspose
open scoped MatrixOrder
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
noncomputable section
namespace Gap
variable {ι I J : Type} [Fintype ι] [DecidableEq ι] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
abbrev M (i : Type) := Matrix i i ℂ
abbrev pt := @partialTranspose I J
def tn (X : M ι) : ℝ := (CFC.sqrt (Xᴴ * X)).trace.re
def state (R : M ι) := R.PosSemidef ∧ R.trace = 1
def ppt (S : M (I × J)) := state S ∧ (pt S).PosSemidef
def neg (R : M (I × J)) : ℝ := (tn (pt R) - 1) / 2
def dist (R S : M (I × J)) : ℝ := tn (pt R - pt S) / 2
def opt (R : M (I × J)) : ℝ := sInf {d | ∃ S, ppt S ∧ d = dist R S}
lemma trpos {A B : M ι} (ha : A.PosSemidef) (hb : B.PosSemidef) : 0 ≤ (A * B).trace.re := by
  let T := CFC.sqrt A
  have ht : T.PosSemidef := nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have hs : T * T = A := CFC.sqrt_mul_sqrt_self A ha.nonneg
  have h := (hb.mul_mul_conjTranspose_same T).trace_nonneg
  rw [ht.isHermitian.eq, trace_mul_cycle, hs] at h
  exact (Complex.nonneg_iff.mp h).1
lemma dual {X F : M ι} (hx : X.IsHermitian) (hp : (1 + F).PosSemidef) (hm : (1 - F).PosSemidef) :
    (F * X).trace.re ≤ tn X := by
  let T := cfc (fun x : ℝ => |x|) X
  have a : X ≤ T := by
    have h := (cfc_le_iff (id : ℝ → ℝ) (fun x => |x|) X (ha := hx.isSelfAdjoint)).2 (fun x _ => le_abs_self x)
    rwa [cfc_id ℝ X hx.isSelfAdjoint] at h
  have b : -X ≤ T := by
    have h := (cfc_le_iff (fun x : ℝ => -id x) (fun x => |x|) X (ha := hx.isSelfAdjoint)).2 (fun x _ => neg_le_abs x)
    rwa [cfc_neg, cfc_id ℝ X hx.isSelfAdjoint] at h
  have p := trpos hp (nonneg_iff_posSemidef.mp (sub_nonneg.mpr a))
  have m := trpos hm (nonneg_iff_posSemidef.mp (sub_nonneg.mpr b))
  simp only [sub_neg_eq_add, add_mul, sub_mul, one_mul, mul_sub, mul_add, trace_add, trace_sub, Complex.add_re, Complex.sub_re] at p m
  have eq : tn X = T.trace.re := by unfold tn T; rw [cfc_abs_eq_sqrt_conjTranspose_mul hx]
  rw [eq]; linarith
lemma ptTr (A B : M (I × J)) : (pt A * pt B).trace = (A * B).trace := by
  have aux (P Q : Matrix (I × J) (I × J) ℂ) : (P * Q).trace = ∑ i, ∑ j, ∑ k, ∑ l, P (i,l) (k,j) * Q (k,j) (i,l) := by
    simp only [trace, diag_apply, Matrix.mul_apply, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro i _
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro k _
    rw [Finset.sum_comm]
  rw [aux A B]
  have e (P Q : Matrix (I × J) (I × J) ℂ) : (P * Q).trace = ∑ i, ∑ j, ∑ k, ∑ l, P (i,j) (k,l) * Q (k,l) (i,j) := by
    simp only [trace, diag_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  rw [e]; rfl

lemma upper {X Y : M ι} (hx : X.IsHermitian) (hy : Y.PosSemidef) (hp : (X+Y).PosSemidef) : tn X ≤ X.trace.re + 2*Y.trace.re := by
  let f : ℝ → ℝ := fun t => if t < 0 then -1 else 1
  let F := cfc f X
  have hc := (Matrix.finite_real_spectrum (A := X)).continuousOn f
  have hp' : (1+F).PosSemidef := by
    apply nonneg_iff_posSemidef.mp
    unfold F
    rw [← cfc_one ℝ X hx.isSelfAdjoint, ← cfc_add X 1 f (hg := hc)]
    apply cfc_nonneg; intro t _; simp [f]; split <;> norm_num
  have hm' : (1-F).PosSemidef := by
    apply nonneg_iff_posSemidef.mp
    unfold F
    rw [← cfc_one ℝ X hx.isSelfAdjoint, ← cfc_sub 1 f X (hg := hc)]
    apply cfc_nonneg; intro t _; simp [f]; split <;> norm_num
  have he : tn X = (F*X).trace.re := by
    have h : (fun t => f t * id t) = (fun t : ℝ => |t|) := by
      funext t; simp only [f,id]; split <;> simp_all only [neg_one_mul, one_mul, abs_of_neg, abs_of_nonneg, not_lt]
    have k := cfc_mul f id X hc (by fun_prop)
    rw [h,cfc_id ℝ X hx.isSelfAdjoint,cfc_abs_eq_sqrt_conjTranspose_mul hx] at k
    unfold tn F; rw [k]
  have u := trpos hp' hy
  have v := trpos hm' hp
  simp only [add_mul,sub_mul,one_mul,mul_add,trace_add,trace_sub,Complex.add_re,Complex.sub_re] at u v
  linarith
lemma lower {R S A B H : M (I × J)} (hr : state R) (hs : ppt S) (ha : A.PosSemidef) (hb : B.PosSemidef)
    (h : H = pt A + B) {l w : ℝ} (hw : 0 < w) (hp : (l • (1 : M (I × J)) + H).PosSemidef)
    (hm : ((w-l) • (1 : M (I × J)) - H).PosSemidef) :
    -(H * pt R).trace.re ≤ w * dist R S := by
  let G := l • (1 : M (I × J)) + H
  let F := 1 - (2/w) • G
  have p : (1+F).PosSemidef := by
    have e : 1+F = (2/w) • ((w-l) • (1 : M (I × J)) - H) := by
      have e' : (2/w)*w = 2 := div_mul_cancel₀ _ hw.ne'
      unfold F G; rw [sub_smul, smul_sub,smul_sub,smul_smul,e',two_smul,smul_add]; abel
    rw [e]; exact hm.smul (by positivity : (0:ℝ) ≤ 2/w)
  have m : (1-F).PosSemidef := by
    unfold F; rw [sub_sub_cancel]; exact hp.smul (by positivity : (0:ℝ) ≤ 2/w)
  have b := dual ((partialTranspose_isHermitian hr.1.isHermitian).sub hs.2.isHermitian) p m
  have eq (T : M (I × J)) : (pt T).trace = T.trace := by simp [Matrix.trace, pt, partialTranspose]
  change (F * (pt R - pt S)).trace.re ≤ tn (pt R - pt S) at b
  have t : 0 ≤ (H * pt S).trace.re := by
    rw [h,add_mul,trace_add,ptTr,Complex.add_re]; exact add_nonneg (trpos ha hs.1.1) (trpos hb hs.2)
  unfold F G at b
  simp only [sub_mul,one_mul,Matrix.smul_mul,add_mul,mul_sub,trace_smul,trace_add,trace_sub,eq,hr.2,hs.1.2,Complex.add_re,Complex.sub_re,Complex.real_smul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at b
  unfold dist
  field_simp at b
  linarith

abbrev K := Fin 2 × Fin 3
abbrev V := K → ℂ
def v (a b c d e f : ℂ) : V := fun i => ![![a,b,c],![d,e,f]] i.1 i.2
def o (x : V) : M K := Matrix.of fun i j => x i * star (x j)
lemma po (x : V) : (o x).PosSemidef := posSemidef_vecMulVec_self_star x
def E (i : K) := o (Pi.single i 1)
lemma pe (i : K) : (E i).PosSemidef := po _
def R (z : ℝ) := o (v (z^2) 0 z 0 (z^2) 0) + E (1,2)
def T (z : ℝ) := 1+z^2+2*z^4
def rho (z : ℝ) := (T z)⁻¹ • R z
def Y (z : ℝ) := (z^6) • E (0,1) + (z^4/2) • o (v 0 1 0 (-1) 0 0)
def A (z : ℝ) := o (v 1 0 (-2*z) 0 1 0)
def B := o (v 0 1 0 (-1) 0 0)
def H (z : ℝ) := pt (A z) + B
lemma tp (z : ℝ) : 0 < T z := by unfold T; positivity
set_option linter.unusedSimpArgs false
macro "entries" : tactic => `(tactic| (
  ext ⟨i,j⟩ ⟨k,l⟩ : 1
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [pt, partialTranspose, R,Y,A,B,H,E,o,v,Pi.single_apply,Matrix.one_apply,Complex.real_smul,map_ofNat] <;> ring))
lemma density (z : ℝ) : state (rho z) := by
  refine ⟨((po _).add (pe (1,2))).smul (inv_nonneg.mpr (tp z).le), ?_⟩
  have e : (R z).trace = (T z : ℂ) := by
    norm_num [R,T,E,o,v,trace,Pi.single_apply,Fintype.sum_prod_type,Fin.sum_univ_succ]; ring
  rw [rho,trace_smul,e,Complex.real_smul,Complex.ofReal_inv,inv_mul_cancel₀ (by exact_mod_cast (tp z).ne')]
lemma repair (z : ℝ) : (pt (R z) + Y z).PosSemidef := by
  have e : pt (R z) + Y z = o (v (z^2) 0 z 0 0 0) + (z^4) • E (1,1) + (z^4/2) • o (v 0 1 0 1 0 0) + o (v 0 (z^3) 0 0 0 1) := by entries
  rw [e]; exact (((po _).add ((pe _).smul (by positivity : 0 ≤ z^4))).add ((po _).smul (by positivity : 0 ≤ z^4/2))).add (po _)
lemma plus (z : ℝ) : ((4*z^2) • (1 : M K) + H z).PosSemidef := by
  have e : (4*z^2) • (1 : M K) + H z = o (v 1 0 (-2*z) 0 0 0) + o (v 0 1 0 0 0 (-2*z)) + (4*z^2) • (E (0,0)+E (0,2)+E (0,1)) + (1+4*z^2) • (E (1,0)+E (1,1)) := by entries
  rw [e]; exact (((po _).add (po _)).add ((((pe _).add (pe _)).add (pe _)).smul (by positivity : 0 ≤ 4*z^2))).add (((pe _).add (pe _)).smul (by positivity : 0 ≤ 1+4*z^2))
lemma minus (z : ℝ) : ((1+8*z^2-4*z^2) • (1 : M K) - H z).PosSemidef := by
  have e : (1+8*z^2-4*z^2) • (1 : M K) - H z = o (v (2*z) 0 1 0 0 0) + o (v 0 (2*z) 0 0 0 1) + (4*z^2) • (E (1,0)+E (1,1)+E (1,2)) := by entries
  rw [e]; exact ((po _).add (po _)).add ((((pe _).add (pe _)).add (pe _)).smul (by positivity : 0 ≤ 4*z^2))
lemma eval (z : ℝ) : (H z * pt (R z)).trace = ((-2*z^4 : ℝ) : ℂ) := by
  have e (P Q : Matrix K K ℂ) : (P * Q).trace = ∑ i, ∑ j, P i j * Q j i := by simp [trace, Matrix.mul_apply]
  rw [e]; norm_num [H,A,B,R,E,o,v,pt,partialTranspose,Pi.single_apply,Fintype.sum_prod_type,Fin.sum_univ_succ]; ring

theorem bounds (z : ℝ) : state (rho z) ∧ neg (rho z) ≤ (z^4+z^6)/T z ∧ 2*z^4 / (T z * (1+8*z^2)) ≤ opt (rho z) := by
  have ht := tp z
  have hw : 0 < 1+8*z^2 := by positivity
  have he : pt (rho z) = (T z)⁻¹ • pt (R z) := rfl
  have hr := density z
  refine ⟨hr, ?_, ?_⟩
  · have hy : (Y z).PosSemidef := ((pe _).smul (by positivity : 0 ≤ z^6)).add ((po _).smul (by positivity : 0 ≤ z^4/2))
    have h := upper (X := pt (rho z)) (partialTranspose_isHermitian hr.1.isHermitian) (hy.smul (inv_nonneg.mpr ht.le)) (by rw [he,← smul_add]; exact (repair z).smul (inv_nonneg.mpr ht.le))
    have e : (pt (rho z)).trace = 1 := by simpa [trace,pt,partialTranspose] using hr.2
    have f : (Y z).trace = ((z^4+z^6 : ℝ) : ℂ) := by
      norm_num [Y,E,o,v,trace,Pi.single_apply,Fintype.sum_prod_type,Fin.sum_univ_succ,Complex.real_smul]; ring
    rw [e,trace_smul,f,Complex.real_smul,← Complex.ofReal_mul, Complex.ofReal_re, Complex.one_re] at h
    unfold neg; rw [div_eq_inv_mul (z^4+z^6)]; linarith
  · have pp : ppt (E (1,2)) := by
      have e : pt (E (1,2)) = E (1,2) := by entries
      refine ⟨⟨pe _, ?_⟩,by rw [e]; exact pe _⟩
      norm_num [E,o,trace,Pi.single_apply,Fintype.sum_prod_type,Fin.sum_univ_succ]
    unfold opt
    refine le_csInf ?_ ?_
    · exact ⟨_,_,pp,rfl⟩
    rintro _ ⟨S,hs,rfl⟩
    have h := lower (H := H z) (A := A z) (B := B) hr hs (po _) (po _) rfl hw (plus z) (minus z)
    rw [he,Matrix.mul_smul,trace_smul,eval,Complex.real_smul,← Complex.ofReal_mul,Complex.ofReal_re] at h
    field_simp at h ⊢; linarith

theorem counterexample : state (rho (1/4)) ∧ neg (rho (1/4)) ≤ 17/4384 ∧ 2/411 ≤ opt (rho (1/4)) ∧ neg (rho (1/4)) < opt (rho (1/4)) := by
  obtain ⟨h,a,b⟩ := bounds (1/4)
  norm_num [T] at a b
  exact ⟨h,a,b,by linarith⟩
theorem refutation : ¬ ∀ (n m : ℕ) (D : M (Fin n × Fin m)), state D → opt D = neg D := by
  intro h
  exact (ne_of_lt counterexample.2.2.2) (h 2 3 _ counterexample.1).symm
open Filter Topology
theorem factor (c : ℝ) (hc : 0 ≤ c) (hc' : c < 2) : ∃ D : M K, state D ∧ c * neg D < opt D := by
  have hh : Continuous (fun z : ℝ => c * (1+z^2) * (1+8*z^2)) := by fun_prop
  have h₀ : ∀ᶠ z : ℝ in 𝓝[>] (0:ℝ), c*(1+z^2)*(1+8*z^2) < 2 := by
    exact (hh.continuousWithinAt (x := 0) (s := Set.Ioi 0)).eventually (gt_mem_nhds (by simpa using hc'))
  obtain ⟨z,hz,h⟩ := (eventually_mem_nhdsWithin.and h₀).exists
  change 0 < z at hz
  obtain ⟨hr,hn,hd⟩ := bounds z
  refine ⟨_,hr,lt_of_le_of_lt (mul_le_mul_of_nonneg_left hn hc) (lt_of_lt_of_le ?_ hd)⟩
  have ht := tp z
  field_simp
  nlinarith [mul_lt_mul_of_pos_right h (show 0 < z^4 by positivity)]
end Gap

namespace Gap
variable {J : Type} [Fintype J] [DecidableEq J]
abbrev L (J : Type) := Fin 2 × J
def cut (b : Fin 2) (X : M (L J)) := (diagonal (fun i : L J => if i.1 = b then (1:ℂ) else 0)) * X * (diagonal (fun i : L J => if i.1 = b then (1:ℂ) else 0))ᴴ
lemma pinch {Y : M (L J)} (hy : Y.PosSemidef) : ∃ Q : M (L J), Q.PosSemidef ∧ (pt Q).PosSemidef ∧ (Q-Y).PosSemidef ∧ Q.trace = Y.trace + Y.trace := by
  let Q := cut 0 Y + cut 1 Y
  have p : Q.PosSemidef := (hy.mul_mul_conjTranspose_same _).add (hy.mul_mul_conjTranspose_same _)
  have e (i j : L J) : Q i j = if i.1 = j.1 then Y i j else 0 := by
    obtain ⟨a,i⟩ := i; obtain ⟨b,j⟩ := j
    fin_cases a <;> fin_cases b <;> simp [Q,cut,Matrix.mul_apply,diagonal_apply,ite_mul,mul_ite]
  have t : pt Q = Qᵀ := by
    ext ⟨a,i⟩ ⟨b,j⟩ : 1
    fin_cases a <;> fin_cases b <;> simp [pt,partialTranspose,e]
  refine ⟨Q+Q,p.add p,?_,?_,?_⟩
  · change (pt Q + pt Q).PosSemidef; rw [t]; exact p.transpose.add p.transpose
  · let U := diagonal (fun i : L J => if i.1 = 0 then (1:ℂ) else -1)
    have eq : Q+Q-Y = U * Y * Uᴴ := by
      ext ⟨a,i⟩ ⟨b,j⟩ : 1
      have hu : Uᴴ = U := by ext r s : 1; simp [U,diagonal_apply,eq_comm]; split_ifs <;> simp_all
      rw [hu,Matrix.mul_diagonal,Matrix.diagonal_mul]
      fin_cases a <;> fin_cases b <;> simp [e]
    rw [eq]; exact hy.mul_mul_conjTranspose_same U
  · simp [trace,e,Finset.sum_add_distrib]
theorem qubitUpper {R : M (L J)} (hr : state R) : opt R ≤ 2 * neg R := by
  let X := pt R
  have hx : X.IsHermitian := partialTranspose_isHermitian hr.1.isHermitian
  have tx : X.trace = 1 := by simpa [X,pt,partialTranspose,trace] using hr.2
  let D := cfc (fun x : ℝ => |x|) X
  have a : X ≤ D := by
    have h := (cfc_le_iff (id : ℝ → ℝ) (fun x => |x|) X (ha := hx.isSelfAdjoint)).2 (fun x _ => le_abs_self x)
    rwa [cfc_id ℝ X hx.isSelfAdjoint] at h
  have b : -X ≤ D := by
    have h := (cfc_le_iff (fun x : ℝ => -id x) (fun x => |x|) X (ha := hx.isSelfAdjoint)).2 (fun x _ => neg_le_abs x)
    rwa [cfc_neg, cfc_id ℝ X hx.isSelfAdjoint] at h
  let Y := (1/2:ℝ) • (D-X)
  have hy : Y.PosSemidef := (nonneg_iff_posSemidef.mp (sub_nonneg.mpr a)).smul (by norm_num : (0:ℝ) ≤ 1/2)
  have hxy : (X+Y).PosSemidef := by
    have e : X+Y = (1/2:ℝ) • (D - -X) := by unfold Y; module
    rw [e]; exact (nonneg_iff_posSemidef.mp (sub_nonneg.mpr b)).smul (by norm_num : (0:ℝ) ≤ 1/2)
  obtain ⟨Q,hq,hpt,hd,ht⟩ := pinch hy
  let q := Q.trace.re
  have h0 : 0 ≤ q := (Complex.nonneg_iff.mp hq.trace_nonneg).1
  have h1 : 0 < 1+q := by positivity
  have qt : Q.trace = (q:ℂ) := Complex.ext rfl (Complex.nonneg_iff.mp hq.trace_nonneg).2.symm
  have qq : q = 2 * neg R := by
    have e : tn (pt R) = D.trace.re := by unfold D; rw [cfc_abs_eq_sqrt_conjTranspose_mul hx]; rfl
    unfold neg; rw [e]; unfold q; rw [ht,Complex.add_re]; unfold Y; rw [trace_smul,trace_sub,tx]; simp [Complex.real_smul]; ring
  let W := (1+q)⁻¹ • (X+Q)
  have hw : W.PosSemidef := by
    have p := hxy.add hd
    rw [show X+Y+(Q-Y) = X+Q by abel] at p
    exact p.smul (inv_nonneg.mpr h1.le)
  have tw : W.trace = 1 := by
    rw [show W = _ from rfl,trace_smul,trace_add,tx,qt,Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_add,Complex.ofReal_one,inv_mul_cancel₀ (by exact_mod_cast h1.ne')]
  have hp : ppt (pt W) := by
    refine ⟨⟨?_,?_⟩,hw⟩
    · exact (hr.1.add hpt).smul (inv_nonneg.mpr h1.le)
    · simpa [pt,partialTranspose,trace] using tw
  have e : X-W+Q = q • W := by
    have h : (1+q) • W = X+Q := smul_inv_smul₀ h1.ne' _
    rw [add_smul,one_smul] at h
    rw [show X-W+Q = X+Q-W by abel,← h]; abel
  have hu := upper (hx.sub hw.isHermitian) hq (by rw [e]; exact hw.smul h0)
  rw [trace_sub,tx,tw,sub_self,Complex.zero_re] at hu
  have he : dist R (pt W) ≤ 2 * neg R := by
    rw [← qq]; change tn (X-W)/2 ≤ Q.trace.re; linarith
  refine le_trans (csInf_le ?_ ?_) he
  · refine ⟨0,?_⟩; rintro _ ⟨S,_,rfl⟩
    unfold dist tn; apply div_nonneg _ (by norm_num)
    exact (Complex.nonneg_iff.mp (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).trace_nonneg).1
  · exact ⟨_,hp,rfl⟩
end Gap


namespace Gap
set_option maxHeartbeats 4800000
set_option linter.unusedSimpArgs false

def betterY := (1 / (256*2048) : ℝ) • o (v 0 33 0 (-32) 0 0)
lemma betterRepair : (pt (R (1/4)) + betterY).PosSemidef := by
  have e : pt (R (1/4)) + betterY =
      o (v (1/16) 0 (1/4) 0 0 0) + (1/256 : ℝ) • E (1,1) +
      (1/(256*2048):ℝ) • o (v 0 31 0 32 0 0) + o (v 0 (1/64) 0 0 0 1) := by
    unfold betterY
    entries
  rw [e]
  exact (((po _).add ((pe _).smul (by norm_num : (0:ℝ) ≤ 1/256))).add ((po _).smul (by norm_num : (0:ℝ) ≤ 1/(256*2048)))).add (po _)
lemma betterNeg : neg (rho (1/4)) ≤ 2113 / (2048*274) := by
  let z : ℝ := 1/4
  have hy : betterY.PosSemidef := (po _).smul (by norm_num : (0:ℝ) ≤ 1/(256*2048))
  have hr := density z
  have he : pt (rho z) = (T z)⁻¹ • pt (R z) := rfl
  have h := upper (X := pt (rho z)) (partialTranspose_isHermitian hr.1.isHermitian) (hy.smul (inv_nonneg.mpr (tp z).le)) (by rw [he,← smul_add]; exact betterRepair.smul (inv_nonneg.mpr (tp z).le))
  have e : (pt (rho z)).trace = 1 := by simpa [trace,pt,partialTranspose] using hr.2
  have f : betterY.trace = (2113/(256*2048) : ℂ) := by
    norm_num [map_ofNat,betterY,o,v,trace,Fintype.sum_prod_type,Fin.sum_univ_succ,Complex.real_smul]
  rw [e,trace_smul,f,Complex.real_smul] at h
  norm_num [T,z, Complex.mul_re, Complex.div_ofNat_re, Complex.div_ofNat_im] at h
  unfold neg; linarith
lemma betterEval : (H (3/14) * pt (R (1/4))).trace = (-94/(49*256) : ℂ) := by
  have e (P Q : Matrix K K ℂ) : (P * Q).trace = ∑ i, ∑ j, P i j * Q j i := by simp [trace, Matrix.mul_apply]
  rw [e]; norm_num [map_ofNat,H,A,B,R,E,o,v,pt,partialTranspose,Pi.single_apply,Fintype.sum_prod_type,Fin.sum_univ_succ]
lemma betterOpt : 94 / (67*274) ≤ opt (rho (1/4)) := by
  have pp : ppt (E (1,2)) := by
    have e : pt (E (1,2)) = E (1,2) := by entries
    refine ⟨⟨pe _, ?_⟩,by rw [e]; exact pe _⟩
    norm_num [E,o,trace,Pi.single_apply,Fintype.sum_prod_type,Fin.sum_univ_succ]
  unfold opt
  refine le_csInf ⟨_,_,pp,rfl⟩ ?_
  rintro _ ⟨S,hs,rfl⟩
  have h := lower (H := H (3/14)) (A := A (3/14)) (B := B) (density (1/4)) hs (po _) (po _) rfl (by norm_num : (0:ℝ) < 1+8*(3/14)^2) (plus (3/14)) (minus (3/14))
  have he : pt (rho (1/4)) = (T (1/4))⁻¹ • pt (R (1/4)) := rfl
  rw [he,Matrix.mul_smul,trace_smul,betterEval,Complex.real_smul] at h
  norm_num [T, Complex.mul_re, Complex.div_ofNat_re, Complex.div_ofNat_im] at h
  linarith
theorem strictComparison : state (rho (1/4)) ∧ 0 < neg (rho (1/4)) ∧
    48 - 8 * Real.sqrt 34 < 271/200 ∧ (271:ℝ)/200 < opt (rho (1/4)) / neg (rho (1/4)) := by
  have hp : 0 < neg (rho (1/4)) := by linarith [qubitUpper (density (1/4)), betterOpt]
  refine ⟨density _, hp, ?_, (lt_div_iff₀ hp).mpr ?_⟩
  · nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 34), Real.sqrt_nonneg 34]
  · linarith [betterOpt, betterNeg]
end Gap
