import Lemmas.PackedCentralDigits
namespace E7Spin12Sp1InstantonComplex.PackedFour.Cert
open Polynomial
abbrev Table := Std.TreeMap ℕ Code
abbrev CV := ℕ → ℂ
noncomputable def pv (p : Pol) : CV := fun n => p.coeff n
def scaled (a : ℤ) (x : Code) := (a*x.1,abs a * x.2)
lemma scale_rep {x : Code} {p : Pol} (h : Rep x p) (a : ℤ) : Rep (scaled a x) (C a*p) := by
  constructor
  · simp [scaled,h.1]
  · intro j; simp only [coeff_C_mul,scaled,abs_mul]; exact mul_le_mul_of_nonneg_left (h.2 _) (abs_nonneg _)
def lead (z : ℤ) := (Nat.xor z.natAbs (z.natAbs-1)).log2 / 40
def red (t : Table) : ℕ → Code → Option Table
  | 0,_ => none
  | f+1,x => if 2*x.2 ≥ base then none else if x.1=0 then some t else
    let k := lead x.1
    let b := base^k
    if x.1 % b != 0 || x.1 % (b*base) == 0 then none else
    match t[k]? with
    | none => some (t.insert k x)
    | some y => let v := (x.1 / b).bmod (2^40); let u := (y.1 / b).bmod (2^40); let g : ℤ := Int.gcd v u; let a := u/g
                if a=0 then none else red t f (combine (-(v/g)) y (scaled a x))
def Fits (S : Submodule ℂ CV) (t : Table) := ∀ (k : ℕ) (x : Code), t[k]? = some x → Rep x (dec x) ∧ pv (dec x) ∈ S
def Tri (t : Table) := ∀ (k : ℕ) (x : Code), t[k]? = some x → Rep x (dec x) ∧ (dec x).coeff k ≠ 0 ∧ ∀ j < k, (dec x).coeff j = 0
private lemma transfer (t : Table) (k : ℕ) (x : Code) (hk : t[k]? = none) (Q : ℕ → Code → Prop) : (∀ j z, (t.insert k x)[j]? = some z → Q j z) ↔ (∀ j z, t[j]? = some z → Q j z) ∧ Q k x := by
  constructor
  · intro h; refine ⟨?_,h k x (by simp)⟩; intro j z hj
    have hne : k ≠ j := by rintro rfl; rw [hk] at hj; contradiction
    exact h j z (by simpa [Std.TreeMap.getElem?_insert,compare_eq_iff_eq,hne] using hj)
  · rintro ⟨h,hr⟩ j z hj; rw [Std.TreeMap.getElem?_insert] at hj; split at hj <;> rename_i hh
    · have hkj := compare_eq_iff_eq.mp hh; subst j; cases hj; exact hr
    · exact h j z hj
private lemma pv_step (a b : ℤ) (p q : Pol) : pv (C b*q + C a*p) = (b:ℂ) • pv q + (a:ℂ) • pv p := by ext j; simp [pv,smul_eq_mul]
lemma red_sound {t s : Table} {f : ℕ} {x : Code} {p : Pol} (h : red t f x = some s) (hr : Rep x p) (ht : Tri t) : Tri s ∧ ∀ S, Fits S s ↔ Fits S t ∧ pv p ∈ S := by
  induction f generalizing x p with
  | zero => contradiction
  | succ f ih =>
    unfold red at h; split at h <;> rename_i hb; · contradiction
    have hs : safe x := by unfold safe; omega
    have small : ∀ j, |p.coeff j| < base := by intro j; have := hr.2 j; have := abs_nonneg (p.coeff j); unfold safe at hs; omega
    split at h <;> rename_i hz
    · cases h; have hp := small_zero (hr.1.symm.trans hz) small; subst p; refine ⟨ht,?_⟩; intro S
      have hh : pv 0 = 0 := by ext; simp [pv]
      simp [hh]
    · dsimp only at h; split at h <;> rename_i hd; · contradiction
      simp only [Bool.or_eq_true, bne_iff_ne,beq_iff_eq,not_or,not_not] at hd
      have div := Int.dvd_iff_emod_eq_zero.mpr hd.1
      have ndiv : ¬base^(lead x.1+1) ∣ eval base p := by rw [←hr.1,pow_succ]; exact fun hh => hd.2 (Int.emod_eq_zero_of_dvd hh)
      split at h <;> rename_i hq
      · cases h; have he := dec_eq hr hs; constructor
        · unfold Tri; rw [transfer _ _ _ hq,he]; exact ⟨ht,hr,high (hr.1 ▸ div) ndiv small,low (hr.1 ▸ div) small⟩
        · intro S; unfold Fits; rw [transfer _ _ _ hq,he]; tauto
      · rename_i y; split at h <;> rename_i ha; · contradiction
        let b := base^lead x.1; let v := (x.1 / b).bmod (2^40); let u := (y.1 / b).bmod (2^40); let g : ℤ := Int.gcd v u; let a := u/g
        let c := -(v/g); have hy := (ht _ _ hq).1
        obtain ⟨tr,hS⟩ := ih h (rep_combine hy (scale_rep hr a) c); refine ⟨tr,?_⟩; intro S; rw [hS]; apply and_congr_right; intro hf
        rw [pv_step,S.add_mem_iff_right (S.smul_mem _ (hf _ _ hq).2),S.smul_mem_iff (by exact_mod_cast ha : (a:ℂ) ≠ 0)]
end E7Spin12Sp1InstantonComplex.PackedFour.Cert
