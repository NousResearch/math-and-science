import Lemmas.PackedCentralRadix
namespace E7Spin12Sp1InstantonComplex.PackedFour.Cert
open Polynomial
open scoped Classical in
noncomputable def dec (x : Code) : Pol := if h : ∃ p : Pol, Rep x p then Classical.choose h else 0
def safe (x : Code) := 2*x.2 < base
lemma dec_eq {x : Code} {p : Pol} (h : Rep x p) (b : safe x) : dec x = p := by
  have H : ∃ q, Rep x q := ⟨p,h⟩
  unfold dec; rw [dite_eq_left H]; apply sub_eq_zero.mp; apply small_zero
  · simp [eval_sub,←(Classical.choose_spec H).1,←h.1]
  · intro j; rw [coeff_sub]; have h1 := (Classical.choose_spec H).2 j; have h2 := h.2 j; have ha := abs_sub ((Classical.choose H).coeff j) (p.coeff j); unfold safe at b; omega
lemma low {p : Pol} {m : ℕ} (h : base^m ∣ eval base p) (hb : ∀ n, |p.coeff n| < base) : ∀ n < m, p.coeff n = 0 := by
  induction m generalizing p with
  | zero => simp
  | succ m ih =>
    have e := congrArg (eval base) (divX_mul_X_add p)
    simp only [eval_add,eval_mul,eval_X,eval_C] at e
    have H : base ∣ eval base p := (dvd_pow_self _ (by omega : m+1 ≠ 0)).trans h
    have h0 := Int.eq_zero_of_abs_lt_dvd (show base ∣ p.coeff 0 from (dvd_add_right (dvd_mul_left _ _)).mp (e ▸ H)) (hb 0)
    rw [h0,add_zero] at e
    rw [pow_succ,←e] at h
    intro j hj; cases j with
    | zero => exact h0
    | succ j => rw [←coeff_divX]; exact ih ((mul_dvd_mul_iff_right (by decide : base ≠ 0)).mp h) (fun n => by simpa [coeff_divX] using hb (n+1)) j (by omega)
lemma high {p : Pol} {m : ℕ} (h : base^m ∣ eval base p) (hn : ¬base^(m+1) ∣ eval base p) (hb : ∀ n, |p.coeff n| < base) : p.coeff m ≠ 0 := by
  induction m generalizing p with
  | zero =>
    intro he; have e := congrArg (eval base) (divX_mul_X_add p); simp only [eval_add,eval_mul,eval_X,eval_C,he,add_zero] at e
    exact hn (by rw [←e,pow_one]; exact dvd_mul_left _ _)
  | succ m ih =>
    have e := congrArg (eval base) (divX_mul_X_add p); have h0 := low h hb 0 (by omega)
    simp only [eval_add,eval_mul,eval_X,eval_C,h0,add_zero] at e
    rw [pow_succ,←e] at h; rw [pow_succ,←e] at hn
    rw [←coeff_divX]; apply ih ((mul_dvd_mul_iff_right (by decide : base ≠ 0)).mp h) (fun hd => hn (mul_dvd_mul_right hd _)) (fun n => by simpa [coeff_divX] using hb (n+1))
end E7Spin12Sp1InstantonComplex.PackedFour.Cert
