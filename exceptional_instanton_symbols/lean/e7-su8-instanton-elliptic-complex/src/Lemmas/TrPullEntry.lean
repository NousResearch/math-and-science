import Lemmas.TrCols
import Lemmas.TrScalar
namespace E7Su8InstantonComplex
noncomputable section
def trOrd (g : Fin 63) (i j : Fin 70) : ℤ := if i < j then su8Entry g i j else if j < i then -su8Entry g j i else 0
private theorem ord_lt (g : Fin 63) (i j : Fin 70) (h : i<j) : trAlt 2 (trCast (su8Form g)) ![trCB i,trCB j] = (su8Entry g i j : ℂ) := by
  let t : IncTuple 2 := ⟨![i,j],Fin.strictMono_iff_lt_succ.mpr (by intro k; fin_cases k; exact h)⟩
  have he : trCB ∘ t.val = ![trCB i,trCB j] := by funext k; fin_cases k <;> rfl
  rw [←he,trAlt_apply]; simp [trCast,su8Form,t]
private theorem swapTwo (F : TrAltCF 2) (u v : TrCV) : F ![v,u] = -F ![u,v] := by
  have e : ![u,v] ∘ Equiv.swap (0:Fin 2) 1 = ![v,u] := by funext i; fin_cases i <;> simp
  rw [←e]; exact F.map_swap _ (by decide : (0:Fin 2) ≠ 1)
private theorem ordCast (g : Fin 63) (i j : Fin 70) : trAlt 2 (trCast (su8Form g)) ![trCB i,trCB j] = (trOrd g i j : ℂ) := by
  rcases lt_trichotomy i j with h|rfl|h
  · simpa [trOrd,h] using ord_lt g i j h
  · rw [(trAlt 2 _).map_eq_zero_of_eq ![trCB i,trCB i] (i := 0) (j := 1) rfl (by decide)]; simp [trOrd]
  · rw [swapTwo _ (trCB j) (trCB i),ord_lt g j i h]; simp [trOrd,h,not_lt.mpr h.le]
private theorem expandTwo (F : TrAltCF 2) (u v x y : TrCV) (a b : ℂ) : F ![u+a•v,x+b•y] = F ![u,x] + b*F ![u,y] + a*F ![v,x] + a*b*F ![v,y] := by
  have e (w : TrCV) : F ![w,x+b•y] = F ![w,x]+b*F ![w,y] := by
    rw [swapTwo F (x+b•y) w,F.map_vecCons_add,F.map_vecCons_smul,swapTwo F w x,swapTwo F w y]; simp [add_comm]
  rw [F.map_vecCons_add,F.map_vecCons_smul,e,e]; simp [smul_eq_mul]; ring
private theorem scaleTwo (F : TrAltCF 2) (u v : TrCV) (a b : ℂ) : F ![a • u,b • v] = a*b*F ![u,v] := by
  rw [F.map_vecCons_smul,swapTwo F (b • v) u,F.map_vecCons_smul,swapTwo F v u]; simp [mul_assoc]
def trR (g : Fin 63) (i j : Fin 70) := trE i * trE j * (trOrd g (trL i) (trL j) - trD i * trD j * trOrd g (trH i) (trH j))
def trI (g : Fin 63) (i j : Fin 70) := trE i * trE j * (trD j * trOrd g (trL i) (trH j) + trD i * trOrd g (trH i) (trL j))
theorem trPullEntry (g : Fin 63) (t : IncTuple 2) : trPull trSplitE 2 (trCast (su8Form g)) t = (trR g (t.val 0) (t.val 1) : ℂ) + (trI g (t.val 0) (t.val 1) : ℂ) * Complex.I := by
  let i := t.val 0; let j := t.val 1
  have he : (fun r => trSplitE (trCB (t.val r))) = ![trSplitE (trCB i),trSplitE (trCB j)] := by funext r; fin_cases r <;> rfl
  rw [trPull_apply,he,trSplitE_col i,trSplitE_col j,trCol,trCol,scaleTwo,expandTwo]; simp only [ordCast,trR,trI,Int.cast_add,Int.cast_mul,Int.cast_sub]; ring_nf; simp [Complex.I_sq]; ring
end
end E7Su8InstantonComplex
