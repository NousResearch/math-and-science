import Mathlib
open Polynomial
namespace V7
noncomputable section
/-- The ramified norm after adjoining a pth root of q is Frobenius, without a separability hypothesis. -/
theorem indexRamifiedNorm {R S : Type*} [CommRing R] [CommRing S] [Nontrivial S] (p : ℕ) [Fact p.Prime] [CharP S p] (e : R →+* S) (q : R) (t : S) (ht : e q = t^p) (B : Polynomial R) (n:ℕ) (hn : B.natDegree ≤ n) : e ((X^p-C q).resultant B p n) = (B.eval₂ e t)^p := by
  rw [←resultant_map_map]
  have h : (X^p-C q).map e = (X-C t)^p := by simp [sub_pow_char,ht]
  rw [h]
  have hd : ((X - C t)^p).natDegree = p := by simp [natDegree_pow']
  have hb : (B.map e).natDegree ≤ n := natDegree_map_le.trans hn
  have H := resultant_pow_left (X-C t) (B.map e) p n (by simp) hb
  simpa only [hd,natDegree_X_sub_C,resultant_X_sub_C_left _ _ _ hb, eval_map] using H
end
end V7
