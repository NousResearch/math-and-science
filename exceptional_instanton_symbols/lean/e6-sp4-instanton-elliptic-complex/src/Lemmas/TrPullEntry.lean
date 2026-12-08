import Lemmas.TrCols
namespace E6Sp4InstantonComplex
noncomputable section
def trOrd (g : Fin 36) (i j : Fin 42) : ℤ := if i < j then splitEntry g i j else if j < i then -splitEntry g j i else 0
private theorem ord_lt (g : Fin 36) (i j : Fin 42) (h : i < j) : trAlt 2 (splitForm g) ![trCB i,trCB j] = (splitEntry g i j : ℂ) := by
  let t : IncTuple 2 := ⟨![i,j],Fin.strictMono_iff_lt_succ.mpr (by intro k; fin_cases k; exact h)⟩
  have he : trCB ∘ t.val = ![trCB i,trCB j] := by funext k; fin_cases k <;> rfl
  rw [←he,trAlt_apply]; rfl
private theorem swapTwo (F : TrAltCF 2) (u v : CV) : F ![v,u] = -F ![u,v] := by
  have e : ![u,v] ∘ Equiv.swap (0:Fin 2) 1 = ![v,u] := by funext i; fin_cases i <;> simp
  rw [←e]; exact F.map_swap _ (by decide : (0:Fin 2) ≠ 1)
private theorem ordCast (g : Fin 36) (i j : Fin 42) : trAlt 2 (splitForm g) ![trCB i,trCB j] = (trOrd g i j : ℂ) := by
  rcases lt_trichotomy i j with h|rfl|h
  · simpa [trOrd,h] using ord_lt g i j h
  · rw [(trAlt 2 _).map_eq_zero_of_eq ![trCB i,trCB i] (i := 0) (j := 1) rfl (by decide)]; simp [trOrd]
  · rw [swapTwo _ (trCB j) (trCB i),ord_lt g j i h]; simp [trOrd,h,not_lt.mpr h.le]
private theorem expandTwo (F : TrAltCF 2) (u v x y : CV) (a b : ℂ) : F ![u+a•v,x+b•y] = F ![u,x] + b*F ![u,y] + a*F ![v,x] + a*b*F ![v,y] := by
  have e (w : CV) : F ![w,x+b•y] = F ![w,x]+b*F ![w,y] := by
    rw [swapTwo F (x+b•y) w,F.map_vecCons_add,F.map_vecCons_smul,swapTwo F w x,swapTwo F w y]; simp [add_comm]
  rw [F.map_vecCons_add,F.map_vecCons_smul,e,e]; simp [smul_eq_mul]; ring
private theorem scaleTwo (F : TrAltCF 2) (u v : CV) (a b : ℂ) : F ![a • u,b • v] = a*b*F ![u,v] := by
  rw [F.map_vecCons_smul,swapTwo F (b • v) u,F.map_vecCons_smul,swapTwo F v u]; simp [mul_assoc]
def trBlock (g : Fin 36) (i j : Fin 42) : ℤ := trOrd g (trLo i) (trLo j) + trD j * trOrd g (trLo i) (trHi j) + trD i * trOrd g (trHi i) (trLo j) + trD i * trD j * trOrd g (trHi i) (trHi j)
theorem trPullEntry (g : Fin 36) (t : IncTuple 2) : trPull trE 2 (splitForm g) t = trCoef (t.val 0)*trCoef (t.val 1)*(trBlock g (t.val 0) (t.val 1) : ℂ) := by
  let i := t.val 0; let j := t.val 1
  have he : (fun r => trE (trCB (t.val r))) = ![trE (trCB i),trE (trCB j)] := by funext r; fin_cases r <;> rfl
  rw [trPull_apply,he,trE_col i,trE_col j,trCol,trCol,scaleTwo,expandTwo]; simp only [ordCast,trBlock,Int.cast_add,Int.cast_mul]; rfl
end
end E6Sp4InstantonComplex
