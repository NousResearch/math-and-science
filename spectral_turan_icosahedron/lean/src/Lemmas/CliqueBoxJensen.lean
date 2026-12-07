import Mathlib
open scoped Classical BigOperators
private theorem icoBoxJ_mean {A : Type*} [Fintype A] [Nonempty A] (f : A → ℝ) (hf : ∀ a, 0 ≤ f a) (k : ℕ) : (𝔼 a, f a)^k ≤ 𝔼 a, (f a)^k := by
  have hn : (Fintype.card A : ℝ) ≠ 0 := by positivity
  have h := Real.pow_arith_mean_le_arith_mean_pow Finset.univ (fun _ : A => (Fintype.card A : ℝ)⁻¹) f (by intros; positivity) (by simp [hn]) (fun a _ => hf a) k
  simpa only [Finset.expect_eq_sum_div_card, Finset.card_univ, ← Finset.mul_sum, div_eq_inv_mul] using h
private theorem icoBoxJ_copy {A : Type*} [Fintype A] (f : A → ℝ) (s : ℕ) : (𝔼 a, f a)^s = 𝔼 t : Fin s → A, ∏ j, f (t j) := by
  classical
  simp only [Finset.expect_eq_sum_div_card, Finset.card_univ, Fintype.card_pi_const, Nat.cast_pow, div_pow, Fintype.sum_pow]
private theorem icoBoxJ_cons {V : Type*} [Fintype V] {d : ℕ} (f : (Fin (d+1) → V) → ℝ) : (𝔼 x, f x) = 𝔼 a, 𝔼 y, f (Fin.cons a y) := by
  let e := Fin.consEquiv (fun _ : Fin (d+1) => V)
  calc
    _ = 𝔼 x : V × (Fin d → V), f (e x) := (Fintype.expect_equiv e _ _ (fun _ => rfl)).symm
    _ = 𝔼 a : V, 𝔼 y : Fin d → V, f (e (a, y)) := by simpa only [Finset.univ_product_univ] using Finset.expect_product Finset.univ Finset.univ (fun x : V × (Fin d → V) => f (e x))
    _ = _ := rfl
private theorem icoBoxJ_iff {V : Type*} {d s : ℕ} (P : (Fin (d+1) → V) → Prop) (a : Fin s → V) (x : Fin d → Fin s → V) : (∀ (p : Fin d → Fin s) (j : Fin s), P (Fin.cons (a j) (fun i => x i (p i)))) ↔ ∀ p : Fin (d+1) → Fin s, P (fun i => (Fin.cons a x : Fin (d+1) → Fin s → V) i (p i)) := by
  constructor
  · intro h p
    convert h (Fin.tail p) (p 0) using 1
    funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp [Fin.tail]
  · intro h p j
    convert h (Fin.cons j p) using 1
    funext i; refine Fin.cases ?_ (fun k => ?_) i <;> simp
theorem icoBoxJensen {V : Type*} [Fintype V] [Nonempty V] (s d : ℕ) (P : (Fin d → V) → Prop) : (𝔼 x : Fin d → V, if P x then (1:ℝ) else 0) ^ (s^d) ≤ 𝔼 x : Fin d → Fin s → V, if ∀ p : Fin d → Fin s, P (fun i => x i (p i)) then (1:ℝ) else 0 := by
  classical
  induction d with
  | zero =>
    simp only [pow_zero, pow_one, Finset.univ_unique, Finset.expect_singleton]
    by_cases h : P default
    · have hh (p : Fin 0 → Fin s) : P (fun i => (default : Fin 0 → Fin s → V) i (p i)) := by rwa [Subsingleton.elim (fun i => (default : Fin 0 → Fin s → V) i (p i)) default]
      simp [h, hh]
    · simp [h]; positivity
  | succ d ih =>
    let F (a : V) (y : Fin d → V) : ℝ := if P (Fin.cons a y) then 1 else 0
    let Q (a : Fin s → V) (y : Fin d → V) := ∀ j, P (Fin.cons (a j) y)
    let H (a : Fin s → V) (y : Fin d → V) : ℝ := if Q a y then 1 else 0
    have hf (a y) : 0 ≤ F a y := by dsimp [F]; positivity
    have hh (a y) : 0 ≤ H a y := by dsimp [H]; positivity
    have hfirst : (𝔼 x : Fin (d+1) → V, if P x then (1:ℝ) else 0)^s ≤ 𝔼 a, 𝔼 y, H a y := by
      rw [icoBoxJ_cons, Finset.expect_comm]
      change (𝔼 y, 𝔼 a, F a y)^s ≤ _
      calc
        _ ≤ 𝔼 y, (𝔼 a, F a y)^s := icoBoxJ_mean _ (fun y => Finset.expect_nonneg (fun a _ => hf a y)) s
        _ = 𝔼 y, 𝔼 a : Fin s → V, H a y := by
          apply Finset.expect_congr rfl; intro y _
          rw [icoBoxJ_copy]; apply Finset.expect_congr rfl; intro a _
          simp [F, H, Q, Finset.prod_boole]
        _ = _ := Finset.expect_comm _ _ _
    rw [pow_succ', pow_mul]
    calc
      _ ≤ (𝔼 a, 𝔼 y, H a y)^(s^d) := pow_le_pow_left₀ (by positivity) hfirst _
      _ ≤ 𝔼 a, (𝔼 y, H a y)^(s^d) := icoBoxJ_mean _ (fun a => Finset.expect_nonneg (fun y _ => hh a y)) _
      _ ≤ 𝔼 a : Fin s → V, 𝔼 x : Fin d → Fin s → V, if ∀ p : Fin d → Fin s, Q a (fun i => x i (p i)) then (1:ℝ) else 0 := by
        apply Finset.expect_le_expect; intro a _
        dsimp only [H]; convert! ih (Q a) using 1 <;> congr!
      _ = _ := by
        rw [icoBoxJ_cons (V := Fin s → V)]
        apply Finset.expect_congr rfl; intro a _; apply Finset.expect_congr rfl; intro x _
        simp only [Q, icoBoxJ_iff]
