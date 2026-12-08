import Lemmas.DeletedSingleMatrix
namespace Spin10InstantonComplex
private def posRow (r : Fin 15) : Fin 32 := ⟨r.val+1,by omega⟩
private def dualKey (g : SG) := g.elim 100 (fun p => 10*p.val.1.val + p.val.2.val)
private def dualTests (g : SG) : List (ℤ × Fin 15) :=
  match dualKey g with
  | 1 => [(-1,0),(-1,1),(2,2),(1,3),(-1,6)]
  | 23 => [(-1,0),(1,1),(1,3),(-1,6)]
  | 45 => [(1,0),(-1,1),(1,3),(-1,6)]
  | 67 => [(1,0),(1,1),(-1,3),(-1,6)]
  | 89 => [(1,0),(1,1),(1,3),(-1,6),(-2,7)]
  | 100 => [(-1,0),(-1,1),(2,2),(1,3),(1,6),(2,7)]
  | _ =>
    let rows : List (Fin 15) := match (delMate g 16).val with
      | 1 => [0,1,2,5] | 2 => [0,1,2,4] | 3 => [0,1,2,3] | 4 => [0,2,3,4]
      | 5 => [0,1,3,4] | 6 => [0,1,3,5] | 8 => [0,2,7,8] | 9 => [0,1,7,8]
      | 10 => [0,1,7,9] | 12 => [0,3,7,11] | _ => []
    rows.map fun r => (-(delCoef g (posRow r)),r)
private def dualInt (g h : SG) : List (ℤ × Fin 15) → ℤ
  | [] => 0
  | (w,r)::rs => w * delEntry h (posRow r) (delMate g (posRow r)) + dualInt g h rs
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
private theorem delDual_cert : ∀ g h : SG, dualInt g h (dualTests g) = if g = h then 4 else 0 := by decide
noncomputable section
private def sample (g : SG) (r : Fin 15) : IncTuple 2 := delPair (posRow r) (delMate g (posRow r)) (by
  have H : (posRow r).val < 16 := by change r.val + 1 < 16; omega
  have := (delMate_props g (posRow r)).2.2.2.2 H
  omega)
private theorem sample_ne (g : SG) (r : Fin 15) (i : Fin 2) : (sample g r).val i ≠ 0 := by
  have h : (0 : Fin 32) < (sample g r).val 0 := by change 0 < (posRow r).val; simp [posRow]
  exact ne_of_gt (h.trans_le ((sample g r).property.monotone (Fin.zero_le i)))
private def DCol (g : SG) := delProj 2 (splitColumn g)
private def coordL (g : SG) (r : Fin 15) : (DelRow 2 → ℂ) →ₗ[ℂ] ℂ := LinearMap.proj (delLower (sample g r) (sample_ne g r))
private theorem coordL_apply (g h : SG) (r : Fin 15) : coordL g r (DCol h) = (delEntry h (posRow r) (delMate g (posRow r)) : ℂ) := by
  change splitColumn h (delLift (delLower _ _)) = _
  rw [delLift_lower]; exact (delEntry_base h (sample g r)).symm
private def dualL (g : SG) : List (ℤ × Fin 15) → (DelRow 2 → ℂ) →ₗ[ℂ] ℂ
  | [] => 0
  | (w,r)::rs => (w : ℂ) • coordL g r + dualL g rs
private theorem dualL_col (g h : SG) (l : List (ℤ × Fin 15)) : dualL g l (DCol h) = (dualInt g h l : ℂ) := by
  induction l with
  | nil => simp [dualL,dualInt]
  | cons p l ih => rcases p with ⟨w,r⟩; simp [dualL,dualInt,coordL_apply,ih]
private theorem DCol_li : LinearIndependent ℂ DCol := by
  rw [Fintype.linearIndependent_iff]; intro f H g
  have h := congrArg (dualL g (dualTests g)) H
  simp only [map_sum,map_smul,map_zero,dualL_col,delDual_cert] at h
  simpa [mul_ite,smul_eq_mul] using h

theorem deletedMatrix_two : ((deletedMatrixZ 0).map (fun q : ℤ => (q : ℂ))).rank = 46 := by
  rw [Matrix.rank_eq_finrank_span_cols]
  have he : ((deletedMatrixZ 0).map (fun q : ℤ => (q : ℂ))).col = DCol := by funext g t; exact baseZ_cast g (delLift t)
  rw [he]; change Module.finrank ℂ (Submodule.span ℂ (Set.range DCol)) = 46
  exact (finrank_span_eq_card DCol_li).trans (by decide)
end
end Spin10InstantonComplex
