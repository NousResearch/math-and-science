import Lemmas.AlbertRanks
import Lemmas.CubicSynthesis
namespace E6InstantonComplex
noncomputable section
abbrev RCLabel := Fin 52 ⊕ Fin 26
abbrev RCColumn := RCLabel × Fin 54
def rcJordan (i : Fin 26) : AC := if i.val < 2 then rawDUnit i.castSucc - rawDUnit 2 else rawDUnit i.succ
lemma rcTr : ∀ i : Fin 26, traceAC (rcJordan i) = 0 := by
  intro i; fin_cases i <;> norm_num [rcJordan,rawDUnit,rawDMap,traceAC,Pi.single_apply]
def rcGen : RCLabel → Form 2
 | .inl i => derivGen (derivPick i)
 | .inr i => jordanMap (rcJordan i)
lemma rcMem (j : RCLabel) : rcGen j ∈ e6Subspace := by
  cases j with
  | inl i => exact Submodule.subset_span (Or.inl ⟨_,_,rfl⟩)
  | inr i => exact Submodule.subset_span (Or.inr ⟨packA (rcJordan i),rcTr i,rfl⟩)
def rcWedge (j : RCColumn) : Form 3 := wedge1 (eVec j.2) (rcGen j.1)
lemma rc_injective (hi : LinearIndependent ℝ rcWedge) : (cubicSynthesis e6Subspace).ker = ⊥ := by
  have hw (j : RCColumn) : rcWedge j ∈ cubicIdeal e6Subspace := Submodule.subset_span ⟨_,_,rcMem _,rfl⟩
  let w (j : RCColumn) : cubicIdeal e6Subspace := ⟨rcWedge j,hw j⟩
  have hl : LinearIndependent ℝ w := hi.of_comp (cubicIdeal e6Subspace).subtype
  have hcard := hl.fintype_card_le_finrank
  have hd := cubicNullityFormula e6Subspace
  rw [albertRanks.1] at hd
  norm_num [RCColumn,RCLabel] at hcard
  apply Submodule.finrank_eq_zero.mp
  omega
set_option maxRecDepth 8000 in
/-- A square integer minor of the explicit frozen cubic columns, allowing separate
nonzero column normalization. Inverting it modulo three suffices. -/
theorem reducedCubic_of_minor (M : Matrix RCColumn RCColumn ℤ) (B : Matrix RCColumn RCColumn (ZMod 3)) (hm : B*(Int.castRingHom (ZMod 3)).mapMatrix M = 1)
    (row : RCColumn → IncTuple 3) (r c : RCColumn → ℝ) (hc : ∀ j, c j ≠ 0)
    (entries : ∀ i j, r i * rcWedge j (row i) = (M i j : ℝ) * c j) : (cubicSynthesis e6Subspace).ker = ⊥ := by
  have hn : M.det ≠ 0 := by
    intro hz; have e := congrArg Matrix.det hm
    rw [Matrix.det_mul,←RingHom.map_det,hz,map_zero,mul_zero,Matrix.det_one] at e
    exact zero_ne_one e
  have hr : ((Int.castRingHom ℝ).mapMatrix M).det ≠ 0 := by
    rw [←RingHom.map_det]; change (M.det : ℝ) ≠ 0; exact_mod_cast hn
  apply rc_injective; apply Fintype.linearIndependent_iff.mpr
  intro a ha
  have hz : ((Int.castRingHom ℝ).mapMatrix M).mulVec (fun j => a j * c j) = 0 := by
    funext i; change (∑ j, (M i j : ℝ) * (a j * c j)) = 0
    have he := congrArg (fun w : Form 3 => w (row i)) ha
    have hsum : ∑ j, a j * (rcWedge j) (row i) = 0 := by simpa [Finset.sum_apply] using he
    calc _ = ∑ j, a j * (r i * rcWedge j (row i)) := by apply Finset.sum_congr rfl; intro j _; rw [entries]; ring
         _ = r i * ∑ j, a j * rcWedge j (row i) := by rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
         _ = 0 := by rw [hsum,mul_zero]
  have h0 := Matrix.mulVec_injective_of_det_ne_zero hr (hz.trans (Matrix.mulVec_zero _).symm)
  intro j; exact (mul_eq_zero.mp (congrFun h0 j)).resolve_right (hc j)
end
end E6InstantonComplex
