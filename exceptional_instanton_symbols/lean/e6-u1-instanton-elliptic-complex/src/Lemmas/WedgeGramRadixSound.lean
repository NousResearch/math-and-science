import Lemmas.WedgeGramFastReplay
namespace E6InstantonComplex.WGPacked
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℤ
def Bound {n : ℕ} (a : Mat n) (b : ℤ) := ∀ i j, |a i j| ≤ b
private lemma boundedMul {n} {a b : Mat n} {u v : ℤ} (ha : Bound a u) (hb : Bound b v) : Bound (a*b) (n*u*v) := by
  intro i j
  simp only [Matrix.mul_apply]
  calc |∑ k, a i k * b k j| ≤ ∑ k, |a i k * b k j| := Finset.abs_sum_le_sum_abs _ _
       _ ≤ ∑ _k : Fin n, u*v := by apply Finset.sum_le_sum; intro k _; rw [abs_mul]; exact mul_le_mul (ha i k) (hb k j) (abs_nonneg _) ((abs_nonneg _).trans (ha i k))
       _ = _ := by simp; ring
private lemma boundedFactor {n} {m : Mat n} {u : ℤ} (h : Bound m u) (s t : ℤ) : Bound (s • m - t • 1) (|s| * u + |t|) := by
  intro i j
  change |s * m i j - t * (1 : Mat n) i j| ≤ _
  calc _ ≤ |s*m i j| + |t*(1:Mat n) i j| := abs_sub _ _
       _ ≤ _ := by
         rw [abs_mul,abs_mul,Matrix.one_apply]
         apply add_le_add (mul_le_mul_of_nonneg_left (h i j) (abs_nonneg _))
         split <;> simp
private lemma mono {n} {m : Mat n} {u v : ℤ} (h : Bound m u) (hu : u ≤ v) : Bound m v := fun i j => (h i j).trans hu
private lemma quarticBound {n} {m : Mat n} (hn : n ≤ 128) (h : Bound m 8192) : Bound (wgIP m) (2^98) := by
  have hn' : (n:ℤ) ≤ 128 := by exact_mod_cast hn
  have ha := boundedFactor h 6 (5*3456)
  have hb := boundedFactor h 27 (29*3456)
  have hc := boundedFactor h 3 (5*3456)
  have hab := boundedMul ha hb
  have hab' := mono hab (show (n:ℤ)*(_ : ℤ)*(_ : ℤ) ≤ 128*(6*8192+5*3456)*(27*8192+29*3456) by norm_num; omega)
  have habc := boundedMul hab' hc
  have habc' := mono habc (show (n:ℤ)*(_ : ℤ)*(_ : ℤ) ≤ 128*(128*(6*8192+5*3456)*(27*8192+29*3456))*(3*8192+5*3456) by norm_num; omega)
  apply mono (boundedMul h habc'); norm_num; omega
private lemma radix_inj {b : ℤ} (hb : 0 < b) : ∀ {n} (f : Fin n → ℤ), (∀ i, |f i| < b) → (∑ i, f i * b ^ i.val) = 0 → ∀ i, f i = 0 := by
  intro n; induction n with
  | zero => intro f _ _ i; exact Fin.elim0 i
  | succ n ih =>
    intro f h hz i
    rw [Fin.sum_univ_succ] at hz
    simp only [Fin.val_zero,pow_zero,mul_one,Fin.val_succ,pow_succ,←mul_assoc,←Finset.sum_mul] at hz
    let z := ∑ k : Fin n, f k.succ * b ^ k.val
    change f 0 + z*b = 0 at hz
    have hd : b ∣ f 0 := ⟨-z,by linarith [mul_comm b z]⟩
    have h0 : f 0 = 0 := by
      by_contra hn
      have hh := Int.natAbs_le_of_dvd_ne_zero hd hn
      have hh' : |b| ≤ |f 0| := by rw [←Int.natCast_natAbs,←Int.natCast_natAbs (f 0)]; exact_mod_cast hh
      rw [abs_of_pos hb] at hh'; exact (not_lt_of_ge hh' (h 0))
    have hz' : z = 0 := by rw [h0,zero_add] at hz; exact (mul_eq_zero.mp hz).resolve_right (ne_of_gt hb)
    exact Fin.cases h0 (ih (fun k => f k.succ) (fun k => h k.succ) hz') i
theorem packedSound {n} (m : Mat n) (hn : n ≤ 128) (h : Bound m 8192) (hz : (wgIP m).mulVec (fun i => (2^100:ℤ)^i.val) = 0) : wgIP m = 0 := by
  ext i j
  apply radix_inj (b:=(2:ℤ)^100) (by positivity) (wgIP m i) _ (congrFun hz i) j
  intro k; exact lt_of_le_of_lt (quarticBound hn h i k) (by norm_num)
end E6InstantonComplex.WGPacked
