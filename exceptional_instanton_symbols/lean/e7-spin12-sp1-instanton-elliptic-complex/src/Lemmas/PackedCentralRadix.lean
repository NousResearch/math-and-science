import Lemmas.PackedCentralInput
namespace E7Spin12Sp1InstantonComplex.PackedFour.Cert
open RankCert Polynomial
abbrev Pol := Polynomial ℤ
abbrev Code := ℤ × ℤ
def base : ℤ := 2^40
noncomputable def poly (idx : ℕ → ℕ) : Row → Pol
  | [] => 0
  | (k,v)::r => monomial (idx k) v + poly idx r
def code (idx : ℕ → ℕ) : Row → Code
  | [] => (0,0)
  | (k,v)::r => let s := code idx r; (v*(base ^ idx k)+s.1,|v|+s.2)
def Rep (c : Code) (p : Pol) := c.1 = eval base p ∧ ∀ n, |p.coeff n| ≤ c.2
lemma repr (idx : ℕ → ℕ) (r : Row) : Rep (code idx r) (poly idx r) := by
  induction r with
  | nil => simp [Rep,code,poly]
  | cons a r ih =>
    obtain ⟨k,v⟩ := a; obtain ⟨h,hb⟩ := ih
    constructor
    · simp [code,poly,eval_monomial,h]
    · intro n; change |(monomial (idx k) v + poly idx r).coeff n| ≤ |v| + (code idx r).2
      rw [coeff_add,coeff_monomial]; refine (abs_add_le ..).trans (add_le_add ?_ (hb n)); split <;> simp
lemma small_zero {p : Pol} (h : eval base p = 0) (hb : ∀ n, |p.coeff n| < base) : p = 0 := by
  have H (n : ℕ) : ∀ q : Pol, eval base q = 0 → (∀ j, |q.coeff j| < base) → q.coeff n = 0 := by
    induction n with
    | zero =>
      intro q he hh
      have e := congrArg (eval base) (divX_mul_X_add q)
      simp only [eval_add,eval_mul,eval_X,eval_C,he] at e
      exact Int.eq_zero_of_abs_lt_dvd ⟨-eval base q.divX,by linarith⟩ (hh 0)
    | succ n ih =>
      intro q he hh
      have e := congrArg (eval base) (divX_mul_X_add q)
      simp only [eval_add,eval_mul,eval_X,eval_C,he] at e
      have h0 := Int.eq_zero_of_abs_lt_dvd (show base ∣ q.coeff 0 from ⟨-eval base q.divX,by linarith⟩) (hh 0)
      rw [h0,add_zero] at e
      rw [←coeff_divX]; exact ih q.divX ((mul_eq_zero.mp e).resolve_right (by decide)) (fun j => by simpa [coeff_divX] using hh (j+1))
  ext n; simpa using H n p h hb
def combine (a : ℤ) (x y : Code) : Code := (a*x.1+y.1,abs a * x.2+y.2)
lemma rep_combine {c d : Code} {p q : Pol} (hc : Rep c p) (hd : Rep d q) (a : ℤ) : Rep (combine a c d) (C a*p+q) := by
  obtain ⟨hc,bc⟩ := hc; obtain ⟨hd,bd⟩ := hd; constructor
  · simp [combine,hc,hd]
  · intro j; simp only [coeff_add,coeff_C_mul,combine]; exact (abs_add_le ..).trans (by rw [abs_mul]; exact add_le_add (mul_le_mul_of_nonneg_left (bc j) (abs_nonneg _)) (bd j))
lemma rep_zero {c : Code} {p : Pol} (hc : Rep c p) (h : c.1 = 0 ∧ c.2 < base) : p = 0 := small_zero (hc.1.symm.trans h.1) fun j => (hc.2 j).trans_lt h.2
end E7Spin12Sp1InstantonComplex.PackedFour.Cert
