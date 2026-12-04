import Lemmas.CuspBranchTransport
open UpperHalfPlane ModularForm
open scoped ModularForm MatrixGroups
namespace V7
noncomputable section
private def rot (p:ℕ) [NeZero p] : Equiv.Perm (Fin (p+1)) := finSuccEquivLast.trans ((Equiv.optionCongr (Equiv.addRight (1:Fin p))).trans finSuccEquivLast.symm)
private lemma rot_last (p:ℕ) [NeZero p] : rot p (Fin.last p) = Fin.last p := by simp [rot]
private lemma rot_cast {p:ℕ} [NeZero p] (i : Fin p) : rot p i.castSucc = (i+1).castSucc := by simp [rot]
private lemma coe_Tpow (m:ℤ) (z:ℍ) : ((ModularGroup.T^m • z : ℍ):ℂ) = (m:ℂ)+z := by rw [modular_T_zpow_smul]; simp
private lemma den_Tpow (m:ℤ) (z:ℍ) : cuspDen (ModularGroup.T^m) z = 1 := by simp [cuspDen,ModularGroup.coe_T_zpow]
private lemma den_T (z:ℍ) : cuspDen ModularGroup.T z = 1 := by simpa using den_Tpow 1 z
private lemma coe_T (z:ℍ) : ((ModularGroup.T • z : ℍ):ℂ) = 1+z := by simpa using coe_Tpow 1 z
lemma cuspBHLast {p:ℕ} (hp:0<p) (z:ℍ) : (cuspBranchH hp (Fin.last p) z : ℂ) = (p:ℂ)*z := by simp [cuspBranchH,branch]
lemma cuspBHCast {p:ℕ} (hp:0<p) (i : Fin p) (z:ℍ) : (cuspBranchH hp i.castSucc z : ℂ) = ((z:ℂ)+i.val)/p := by simp [cuspBranchH,branch,i.isLt.ne]
theorem cuspTransportT (p : ℕ) (hp : 3<p) : cuspTransport p (by omega) ModularGroup.T := by
  have : NeZero p := ⟨by omega⟩
  refine ⟨rot p, ?_⟩
  intro i
  induction i using Fin.lastCases with
  | last =>
    intro z; refine ⟨ModularGroup.T^(p:ℤ), ?_, ?_⟩
    · apply UpperHalfPlane.ext; rw [rot_last,coe_Tpow,cuspBHLast,cuspBHLast,coe_T]; push_cast; ring
    · rw [rot_last,den_Tpow,den_T]; simp
  | cast i =>
    intro z; rw [rot_cast]
    let j := i+1
    let m : ℕ := (i.val+1)/p
    have hv : j.val = (i.val+1)%p := by
      change (i+1:Fin p).val = _
      rw [Fin.val_add,Fin.coe_ofNat_eq_mod p 1,Nat.mod_eq_of_lt (by omega : 1<p)]
    have he : i.val+1 = m*p+j.val := by rw [hv]; exact (Nat.div_add_mod' _ _).symm
    have hC : (i.val:ℂ)+1 = (m:ℂ)*p+j.val := by exact_mod_cast he
    refine ⟨ModularGroup.T^(m:ℤ), ?_, ?_⟩
    · apply UpperHalfPlane.ext; rw [coe_Tpow,cuspBHCast,cuspBHCast,coe_T]; push_cast
      change (1 + (z:ℂ) + i.val) / p = (m:ℂ)+((z:ℂ)+j.val)/p
      field_simp [show (p:ℂ)≠0 by exact_mod_cast (show p≠0 by omega)]
      linear_combination hC
    · rw [den_Tpow,den_T]; simp [cuspIdxDen,i.isLt.ne,(i+1).isLt.ne]
end
end V7
