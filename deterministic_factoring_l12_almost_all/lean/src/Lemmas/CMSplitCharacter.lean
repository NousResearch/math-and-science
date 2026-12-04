import Lemmas.SpectralPrimeSampler
namespace V7
private def cmJac (d : ℤ) (n : ℕ) : ℤ := if Odd n then jacobiSym d n else 0
private lemma cmJacMod (d : ℤ) (n : ℕ) : cmJac d (n % (4*d.natAbs)) = cmJac d n := by
  have h : Odd (n%(4*d.natAbs)) ↔ Odd n := by simp only [Nat.odd_iff];rw [Nat.mod_mod_of_dvd _ (show 2∣4*d.natAbs by omega)]
  by_cases hn : Odd n
  · simp only [cmJac,ite_eq_left hn,ite_eq_left (h.mpr hn)];exact (jacobiSym.mod_right d hn).symm
  · simp [cmJac,hn,h]
private lemma cmJacMul (d : ℤ) (n m : ℕ) : cmJac d (n*m) = cmJac d n * cmJac d m := by
  by_cases hn : Odd n <;> by_cases hm : Odd m <;> simp [cmJac,Nat.odd_mul,hn,hm]
  have : NeZero n := ⟨by rintro rfl;simp at hn⟩
  have : NeZero m := ⟨by rintro rfl;simp at hm⟩
  exact jacobiSym.mul_right d n m
noncomputable def cmSplitCharacter (d : ℤ) (hd : d≠0) : DirichletCharacter ℂ (4*d.natAbs) := by
  let M := 4*d.natAbs
  have ha : 0<d.natAbs := Int.natAbs_pos.mpr hd
  have : Fact (1<M) := ⟨by dsimp [M];omega⟩
  have : NeZero M := ⟨by dsimp [M];omega⟩
  change MulChar (ZMod M) ℂ
  refine ⟨⟨⟨fun x => (cmJac d x.val : ℂ),?_⟩,?_⟩,?_⟩
  · simp [ZMod.val_one,cmJac,jacobiSym.one_right]
  · intro x y;change (cmJac d (x*y).val:ℂ)=_;rw [ZMod.val_mul,cmJacMod,cmJacMul];push_cast;rfl
  · intro x hx
    change (cmJac d x.val : ℂ)=0
    suffices h : cmJac d x.val = 0 by simp [h]
    by_cases h : Odd x.val
    · rw [cmJac,ite_eq_left h,jacobiSym.eq_zero_iff]
      refine ⟨by intro h0;rw [h0] at h;simp at h,?_⟩
      intro hg; apply hx;rw [←ZMod.natCast_zmod_val x,ZMod.isUnit_iff_coprime]
      apply Nat.Coprime.mul_right
      · exact (Nat.coprime_two_right.mpr h).pow_right 2
      · rw [Int.gcd_def,Int.natAbs_natCast] at hg;exact Nat.Coprime.symm hg
    · simp [cmJac,h]
theorem cmJacobiExists (d : ℤ) (hd : d≠0) : ∃ χ : DirichletCharacter ℂ (4*d.natAbs), ∀ n : ℕ, Odd n → χ n = (jacobiSym d n : ℂ) := by
  refine ⟨cmSplitCharacter d hd,?_⟩;intro n hn
  change (cmJac d ((n:ZMod (4*d.natAbs)).val):ℂ)=_
  rw [ZMod.val_natCast,cmJacMod,cmJac,ite_eq_left hn]
end V7
