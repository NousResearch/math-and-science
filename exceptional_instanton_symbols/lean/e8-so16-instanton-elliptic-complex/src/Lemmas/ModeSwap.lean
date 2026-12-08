import Lemmas.QuarticXorRank
namespace E8So16InstantonComplex
noncomputable section
abbrev Sw := Fin 7
def swBit (k : Sw) (a : ℕ) := if (a >>> k.val)%2 = (a >>> (k.val+1))%2 then a else a ^^^ (3 <<< k.val)
def swIdx (k : Sw) (i : Fin 128) := unmask (swBit k (splitMask i))
def swSgn (k : Sw) (a : ℕ) : ℤ := if (a >>> k.val)%4=3 then -1 else 1
lemma swInvol : ∀ k i, swIdx k (swIdx k i) = i := by decide +kernel
lemma swMask : ∀ k i, splitMask (swIdx k i) = swBit k (splitMask i) := by decide +kernel
private theorem swSgnInv : ∀ k i, swSgn k (splitMask i)*swSgn k (splitMask (swIdx k i)) = 1 := by decide +kernel
lemma swSgnSame : ∀ k i, swSgn k (splitMask (swIdx k i)) = swSgn k (splitMask i) := by decide +kernel
lemma swIdx0 : ∀ k, swIdx k 0 = 0 := by decide +kernel
def swPerm (k : Sw) : Equiv.Perm (Fin 128) := ⟨swIdx k,swIdx k,swInvol k,swInvol k⟩
def swLin (k : Sw) : CV →ₗ[ℂ] CV where
  toFun x i := (swSgn k (splitMask i) : ℂ) * x (swIdx k i)
  map_add' x y := by funext i; simp [mul_add]
  map_smul' c x := by funext i; simp; ring
def swChange (k : Sw) : CV ≃ₗ[ℂ] CV := LinearEquiv.ofInvolutive (swLin k) (by intro x; funext i; change (swSgn k (splitMask i) : ℂ)*((swSgn k (splitMask (swIdx k i)) : ℂ)*x (swIdx k (swIdx k i))) = _; rw [← mul_assoc,← Int.cast_mul,swSgnInv,swInvol,Int.cast_one,one_mul])
lemma sw_basis (k : Sw) (i : Fin 128) : swChange k (csBasis i) = (swSgn k (splitMask i) : ℂ) • csBasis (swIdx k i) := by
  funext j; change (swSgn k (splitMask j) : ℂ) * csBasis i (swIdx k j) = _
  have he : swIdx k j = i ↔ j = swIdx k i := ⟨fun h => by rw [← h,swInvol],fun h => by rw [h,swInvol]⟩
  by_cases hj : j = swIdx k i <;> simp [csBasis,Pi.basisFun_apply,he,hj,smul_eq_mul,swInvol,swSgnSame]
end
end E8So16InstantonComplex
