import Mathlib
namespace V7.Lambert
private theorem index_shift {R : Type*} [Zero R] (F : ℕ → ℤ → R) (hinv : ∀ n k, F n (-k) = F n k) (hdiag : ∀ i j : ℕ, F j ((i:ℤ)-j) = F i ((j:ℤ)-i)) (hsupp : ∀ n k : ℕ, n < k → F n (-(k:ℤ))=0) (n k : ℕ) (hk : 0<k) : F n (k:ℤ)=0 := by
  have hstep (j : ℕ) : F (j+k) (k:ℤ) = F j (k:ℤ) := by
    have H := hdiag (j+k) j
    rw [show ((j+k:ℕ):ℤ)-j = (k:ℤ) by omega, show (j:ℤ)-(j+k:ℕ) = -(k:ℤ) by omega,hinv] at H
    exact H.symm
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n<k
    · rw [← hinv]; exact hsupp n k h
    · rw [← Nat.sub_add_cancel (by omega : k ≤ n), hstep]
      apply ih
      omega
 theorem annularRigidity {R : Type*} [CommRing R] (F : ℕ → LaurentPolynomial R) (hinv : ∀ n k, (F n).coeff (-k) = (F n).coeff k) (hdiag : ∀ i j : ℕ, (F j).coeff ((i:ℤ)-j) = (F i).coeff ((j:ℤ)-i)) (hsupp : ∀ n k : ℕ, n < k → (F n).coeff (-(k:ℤ))=0) (hnorm : ∀ n, (F n).coeff.sum (fun _ x => x)=0) (n : ℕ) : F n = 0 := by
  have h := index_shift (fun n => (F n).coeff) hinv hdiag hsupp n
  have hh (i : ℤ) (hi : i≠0) : (F n).coeff i = 0 := by
    cases i with
    | ofNat k => exact h k (Nat.pos_of_ne_zero (fun e => hi (by subst k; rfl)))
    | negSucc k => exact (hinv n (k+1:ℕ)).trans (h (k+1) (by omega))
  have he : F n = LaurentPolynomial.C ((F n).coeff 0) := by
    apply AddMonoidAlgebra.ext; ext i
    by_cases h0 : i=0 <;> simp [h0,LaurentPolynomial.C_apply,hh]
  rw [he]; suffices (F n).coeff 0=0 by rw [this,map_zero]
  have H := hnorm n
  let c := (F n).coeff 0
  change F n = LaurentPolynomial.C c at he
  rw [he] at H
  change (Finsupp.single (0:ℤ) c).sum (fun _ x => x) = 0 at H
  simpa only [Finsupp.sum_single_index, id_eq] using H
end V7.Lambert
