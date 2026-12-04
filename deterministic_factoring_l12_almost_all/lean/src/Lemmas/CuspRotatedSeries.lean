import Lemmas.CuspNormalizedBranchSeries
import Lemmas.CuspAnalyticNorm
open Polynomial
namespace V7
noncomputable section
abbrev PairEval (q : ℂ) (v : PowerSeries R6 × ℂ) := HasSum (fun n => (PowerSeries.map rc v.1).coeff n * q^n) v.2
def cuspEvaluationPairs (q:ℂ) : Subring (PowerSeries R6 × ℂ) where
  carrier := {v | PairEval q v}
  zero_mem' := by simp [PairEval]
  one_mem' := by
    change HasSum (fun n => (PowerSeries.map rc 1).coeff n * q^n) 1
    rw [map_one]; apply (hasSum_ite_eq (0:ℕ) (1:ℂ)).congr_fun
    intro n; rw [PowerSeries.coeff_one]; split_ifs with h <;> simp_all
  add_mem' := by
    intro a b ha hb
    apply ((show PairEval q a from ha).add (show PairEval q b from hb)).congr_fun
    intro n; simp [add_mul]
  neg_mem' := by
    intro a ha
    apply (show PairEval q a from ha).neg.congr_fun
    intro n; simp
  mul_mem' := by
    intro a b ha hb
    change HasSum (fun n => (PowerSeries.map rc (a.1*b.1)).coeff n * q^n) (a.2*b.2)
    rw [map_mul]; exact cuspCauchyProduct ha hb
private lemma resSummable (p : ℕ) (hp : 0 < p) (r : Fin p) (t : ℂ) (ht : t ≠ 0) (c : ℕ → ℂ) (h : Summable (fun n => c n * t^n)) : Summable (fun m => c (m*p+r.val) * (t^p)^m) := by
  let i := fun m : ℕ => m*p+r.val
  have hi : Function.Injective i := fun a b hab => Nat.eq_of_mul_eq_mul_right hp (Nat.add_right_cancel hab)
  have H := h.comp_injective hi
  apply (summable_mul_right_iff (pow_ne_zero r.val ht)).mp
  apply H.congr
  intro m
  dsimp [i]; rw [pow_add, Nat.mul_comm m p, pow_mul]; ring
/-- Exceptional pz branches: insert zero coefficients between terms. -/
theorem cuspExpandHasSum {A : PowerSeries ℂ} (p : ℕ) (hp : p ≠ 0) (q a : ℂ) (ha : HasSum (fun n => A.coeff n * (q^p)^n) a) : HasSum (fun n => ((PowerSeries.expand p hp) A).coeff n * q^n) a := by
  let i := fun m : ℕ => p*m
  have hi : Function.Injective i := fun a b hab => Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hp) hab
  apply (hi.hasSum_iff _).1
  · apply ha.congr_fun
    intro m
    simp only [Function.comp_apply,i,PowerSeries.coeff_expand,dvd_mul_right,ite_true,Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hp),pow_mul]
  · intro n hn
    have hnd : ¬ p ∣ n := fun ⟨m,hm⟩ => hn ⟨m,hm.symm⟩
    rw [PowerSeries.coeff_expand,if_neg hnd,zero_mul]
/-- The uniform integral power series for the norm of p rotated branches. -/
theorem cuspRotatedSeries (p : ℕ) (hp : 0 < p) (c : ℕ → R6) : ∃ A : PowerSeries R6, ∀ (ζ t : ℂ) (a : Fin p → ℂ), IsPrimitiveRoot ζ p → t ≠ 0 → (∀ i : Fin p, HasSum (fun n => rc (c n) * (ζ^i.val*t)^n) (a i)) → HasSum (fun n => (PowerSeries.map rc A).coeff n * (t^p)^n) (∏ i, a i) := by
  let s (r : Fin p) := PowerSeries.mk (fun m => c (m*p+r.val))
  let L {R : Type} [CommRing R] (Q : R) : Polynomial R := X^p-C Q
  let B {R : Type} [CommRing R] (v : Fin p → R) : Polynomial R := ∑ r : Fin p, C (v r)*X^r.val
  refine ⟨(L PowerSeries.X).resultant (B s) p p, ?_⟩
  intro ζ t a hζ ht ha
  let q := t^p
  let T := cuspEvaluationPairs q
  let x : T := ⟨(PowerSeries.X,q),by
    change HasSum (fun n => (PowerSeries.map rc PowerSeries.X).coeff n * q^n) q
    rw [PowerSeries.map_X]; apply (hasSum_ite_eq (1:ℕ) q).congr_fun
    intro n; rw [PowerSeries.coeff_X]; split_ifs with hn <;> simp_all⟩
  have hs : Summable (fun n => rc (c n) * t^n) := by simpa using (ha ⟨0,hp⟩).summable
  let b (r : Fin p) := ∑' m:ℕ, rc (c (m*p+r.val))*q^m
  let v (r : Fin p) : T := ⟨(s r,b r), by
    change HasSum (fun n => (PowerSeries.map rc (s r)).coeff n*q^n) (b r)
    simp only [s,PowerSeries.coeff_map,PowerSeries.coeff_mk]
    exact (resSummable p hp r t ht (fun n => rc (c n)) hs).hasSum⟩
  let f := (RingHom.fst _ _).comp T.subtype
  let g := (RingHom.snd _ _).comp T.subtype
  let N := (L x).resultant (B v) p p
  have hn := N.property
  change HasSum (fun n => (PowerSeries.map rc (f N)).coeff n * q^n) (g N) at hn
  have H {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (y : R) (u : Fin p → R) : φ ((L y).resultant (B u) p p) = (L (φ y)).resultant (B (fun r => φ (u r))) p p := by
    have hL : (L y).map φ = L (φ y) := by simp [L]
    have hB : (B u).map φ = B (fun r => φ (u r)) := by dsimp [B]; rw [Polynomial.map_sum];simp
    rw [← hL, ← hB];exact (resultant_map_map _ _ _ _ _).symm
  have hF : f N = (L PowerSeries.X).resultant (B s) p p := H f x v
  have hG : g N = (L q).resultant (B b) p p := H g x v
  rw [hF,hG] at hn
  rw [show (L q).resultant (B b) p p = ∏ i, a i from cuspAnalyticNorm p hp ζ t hζ ht (fun n => rc (c n)) a ha] at hn
  exact hn
end
end V7
