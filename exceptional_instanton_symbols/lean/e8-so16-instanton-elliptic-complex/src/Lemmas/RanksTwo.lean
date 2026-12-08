import Lemmas.TwoSupport
import Lemmas.TwoBlockAssembly
import Lemmas.SparseRank
namespace E8So16InstantonComplex
-- Encode each selected pair of spinor coordinates as 128 * row + column.
private def qCodes : List ℕ := [193,5611,3160,6514,838,5740,4063,6901,450,323,839,192,449,195,711,320,705,197,455,576,1217,201,459,1088,2241,209,467,2112,4289,225,483,4160,12256,4000,3873,12129,321,194,583,448,577,196,327,704,1089,200,331,1216,2113,208,339,2240,4161,224,355,4288,12257,4001,3872,12128,578,324,199,832,1090,328,203,1344,2114,336,211,2368,4162,352,227,4416,12258,4002,3744,12000,1092,584,205,1600,2116,592,213,2624,4164,608,229,4672,12260,4004,3488,11744,2120,1104,217,3136,4168,1120,233,5184,12264,4008,2976,11232,4176,2144,241,6208,12272,4016,1952,10208,14320,6064,1936,10192]
private def qr (i : Fin 120) := Fin.ofNat 128 (qCodes.getD i.val 0 / 128)
private def qc (i : Fin 120) := Fin.ofNat 128 (qCodes.getD i.val 0 % 128)
private theorem qOK : ∀ i, 0 < qr i ∧ qr i < qc i := by decide +kernel
private def qt (i : Fin 120) : IncTuple 2 := ⟨![qr i,qc i], Fin.strictMono_iff_lt_succ.mpr (fun k => by fin_cases k; exact (qOK i).2)⟩
private theorem qKeep (i : Fin 120) (d : Bool) : notDeleted d (qt i) := by
  right; intro j; fin_cases j
  · exact ne_of_gt (qOK i).1
  · exact ne_of_gt ((qOK i).1.trans (qOK i).2)
private def qZ (i j : Fin 120) : ℤ := bSgn (splitMask (qr i)) * splitOp j (splitMask (qr i) ^^^ 255) (splitMask (qc i))
private def embed8 (i : Fin 8) : Fin 120 := ⟨i.val,by omega⟩
-- Signed Hadamard dual on the eight Cartan rows, single signed evaluations on the roots.
private def qPair (i j : Fin 120) : ℤ := if i.val < 8 then ∑ k : Fin 8, qZ (embed8 k) i * qZ (embed8 k) j else qZ i i * qZ i j
private def qNorm (i : Fin 120) : ℤ := if i.val < 8 then 8 else 1
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 10000 in
private theorem qGram : ∀ i j, qPair i j = if i=j then qNorm i else 0 := by decide +kernel
private noncomputable def qEval (i : Fin 120) : CF 2 →ₗ[ℂ] ℂ := LinearMap.proj (qt i)
private noncomputable def qDual (i : Fin 120) : CF 2 →ₗ[ℂ] ℂ :=
  if i.val < 8 then ∑ k : Fin 8, (qZ (embed8 k) i : ℂ) • qEval (embed8 k) else (qZ i i : ℂ) • qEval i
private theorem qEval_apply (i j : Fin 120) (d : Bool) : qEval i (rowFilter (notDeleted d) (splitForm j)) = (qZ i j : ℂ) := by
  classical
  change (if notDeleted d (qt i) then splitForm j (qt i) else 0) = _
  rw [ite_eq_left (qKeep i d)]; rfl
private theorem qDual_apply (i j : Fin 120) (d : Bool) : qDual i (rowFilter (notDeleted d) (splitForm j)) = if i=j then (qNorm i : ℂ) else 0 := by
  calc
    _ = (qPair i j : ℂ) := by
      by_cases h : i.val < 8 <;> simp [qDual,qPair,h,LinearMap.sum_apply,LinearMap.smul_apply,qEval_apply,smul_eq_mul]
    _ = _ := by rw [qGram]; simp
private theorem qIndependent (d : Bool) : LinearIndependent ℂ (fun g => rowFilter (notDeleted d) (splitForm g)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have h := congrArg (qDual i) hc
  simp only [map_sum,map_smul, qDual_apply, map_zero,smul_eq_mul,mul_ite,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true] at h
  have hn : (qNorm i : ℂ) ≠ 0 := by by_cases hi : i.val < 8 <;> norm_num [qNorm,hi]
  exact (mul_eq_zero.mp h).resolve_right hn

theorem ranks_two : blockTotal 2 false = 120 ∧ blockTotal 2 true = 120 := by
  obtain ⟨wt,h⟩ := quadratic_homogeneous
  exact ⟨quadratic_block_assembly false wt h (qIndependent false), quadratic_block_assembly true wt h (qIndependent true)⟩
end E8So16InstantonComplex
