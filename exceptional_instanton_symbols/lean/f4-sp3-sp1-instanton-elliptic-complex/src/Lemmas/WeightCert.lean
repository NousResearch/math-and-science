import Lemmas.SplitSparseRestrict
namespace F4Sp3Sp1InstantonComplex
def whi : Fin 24 → ℤ := ![0,2,2,0,8,8,0,32,32,3,3,5,5,15,15,17,17,12,12,20,20,0,128,-128]
def wpartner : Fin 24 → Fin 24 := ![0,2,1,3,5,4,6,8,7,10,9,12,11,14,13,16,15,18,17,20,19,21,22,23]
def wsign : Fin 24 → ℤ := ![1,1,1,1,1,1,1,1,1,-1,-1,1,1,-1,-1,1,1,-1,-1,1,1,1,1,1]
noncomputable def piece {k : ℕ} (w : ℤ) : CF k →ₗ[ℂ] CF k where
  toFun a t := if (∑ j,wt (t.val j))=w then a t else 0
  map_add' a b := by ext t; split <;> simp_all
  map_smul' c a := by ext t; split <;> simp_all
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 20000 in
theorem weight_pair_cert (g : Fin 24) (i j : Fin 28) (h : i < j) : (splitEntry g i j = 0 ∨ wt i + wt j = whi g ∨ wt i + wt j = -whi g) ∧ (if wt i + wt j = whi g then 2 * splitEntry g i j else 0) = splitEntry g i j + wsign g * splitEntry (wpartner g) i j := by
  revert h j i g
  simp only [fastSplitEntry_spec]
  decide +kernel
end F4Sp3Sp1InstantonComplex
