import Lemmas.CubicAbsorption
namespace Spin10InstantonComplex
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
theorem cS_flip : ∀ (g : CGen) (b : CSlot), cS g (b ^^^ cD g) = -cS g b := by decide +kernel
theorem cEnt_skew (g : CGen) (x y : CSlot) : cEnt g x y = -cEnt g y x := by
  have K : (x = y ^^^ cD g) ↔ (y = x ^^^ cD g) := by simp only [Fin.ext_iff,cXv]; constructor <;> intro H <;> rw [H] <;> simp
  by_cases H : x = y ^^^ cD g
  · simp only [cEnt,ite_eq_left H,ite_eq_left (K.mp H)]; rw [H,cS_flip,neg_neg]
  · simp only [cEnt,ite_eq_right H,ite_eq_right (mt K.mpr H),neg_zero]
private theorem cSwap (h : CSlot) (g : CGen) (x y z : CSlot) : cTerm h g x z y = -cTerm h g x y z := by
  unfold cTerm; split <;> simp [cEnt_skew g z y]
theorem cSwap₁ (h : CSlot) (g : CGen) (x y z : CSlot) : cVal h g y x z = -cVal h g x y z := by unfold cVal; rw [cSwap h g z x y]; ring
theorem cSwap₂ (h : CSlot) (g : CGen) (x y z : CSlot) : cVal h g x z y = -cVal h g x y z := by unfold cVal; rw [cSwap h g x y z]; ring
private theorem cOrdered (F : CSlot → CSlot → CSlot → ℝ) (s1 : ∀ x y z, F y x z = -F x y z) (s2 : ∀ x y z, F x z y = -F x y z) (H : ∀ x y z, x < y → y < z → F x y z = 0) (x y z : CSlot) : F x y z = 0 := by
  by_cases hxy : x = y
  · subst y; linarith [s1 x x z]
  by_cases hyz : y = z
  · subst z; linarith [s2 x y y]
  by_cases hxz : x = z
  · subst z; linarith [s2 x x y,s1 x x y]
  have t1 (a b c : CSlot) : F b a c = 0 ↔ F a b c = 0 := by rw [s1 a b c]; simp
  have t2 (a b c : CSlot) : F a c b = 0 ↔ F a b c = 0 := by rw [s2 a b c]; simp
  rcases lt_or_gt_of_ne hxy with a|a <;> rcases lt_or_gt_of_ne hyz with b|b <;> rcases lt_or_gt_of_ne hxz with c|c
  all_goals first | exact H _ _ _ a b | exact (t1 _ _ _).mpr (H _ _ _ a c) | exact (t2 _ _ _).mpr (H _ _ _ c b) | exact (t1 _ _ _).mpr ((t2 _ _ _).mpr (H _ _ _ b c)) | exact (t2 _ _ _).mpr ((t1 _ _ _).mpr (H _ _ _ c a)) | exact (t1 _ _ _).mpr ((t2 _ _ _).mpr ((t1 _ _ _).mpr (H _ _ _ b a)))
theorem cRelation (a : CSlot × RealGen → ℝ) (H : (∑ p : CSlot × RealGen, a p • cNorm p.1 (some p.2)) = 0) (x y z : CSlot) : (∑ p : CSlot × RealGen, a p * (cVal p.1 (some p.2) x y z : ℝ)) = 0 := by
  apply cOrdered (fun x y z => ∑ p : CSlot × RealGen, a p * (cVal p.1 (some p.2) x y z : ℝ)) _ _ _ x y z
  · intro l m n; simp only [fun h g => cSwap₁ h g l m n,Int.cast_neg,mul_neg,Finset.sum_neg_distrib]
  · intro l m n; simp only [fun h g => cSwap₂ h g l m n,Int.cast_neg,mul_neg,Finset.sum_neg_distrib]
  · intro l m n hl hm
    let t : IncTuple 3 := ⟨![l,m,n],Fin.strictMono_iff_lt_succ.mpr (by intro i; fin_cases i <;> first | exact hl | exact hm)⟩
    have he := congrArg (EuclideanSpace.proj (𝕜 := ℝ) t) H
    simp only [map_sum,map_smul,map_zero] at he
    change (∑ p : CSlot × RealGen, a p * (cNorm p.1 (some p.2) t)) = 0 at he
    simpa [cNorm_eval,t] using he
end Spin10InstantonComplex
