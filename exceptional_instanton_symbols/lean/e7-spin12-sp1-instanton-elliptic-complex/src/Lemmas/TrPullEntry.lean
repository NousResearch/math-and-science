import Lemmas.TrCols
import Lemmas.TrScalar
namespace E7Spin12Sp1InstantonComplex
noncomputable section
abbrev trForm : Fin 69 → Form 2 := Fin.append spin12Form sp1Form
def trZ (g : Fin 69) (i j : Fin 64) : ℤ := Fin.append (fun h => spin12Entry h i j) (fun q => sp1Entry q i j) g
def trOrd (g : Fin 69) (i j : Fin 64) : ℤ := if i < j then trZ g i j else if j < i then -trZ g j i else 0
private theorem ord_lt (g : Fin 69) (i j : Fin 64) (h : i<j) : cfAlt 2 (scalarCast (trForm g)) ![cb i,cb j] = (trZ g i j : ℂ) := by
  let t : IncTuple 2 := ⟨![i,j],Fin.strictMono_iff_lt_succ.mpr (by intro k; fin_cases k; exact h)⟩
  have he : cb ∘ t.val = ![cb i,cb j] := by funext k; fin_cases k <;> rfl
  rw [←he,cfAlt_apply]; induction g using Fin.addCases (m:=66) (n:=3) <;> simp only [trForm,trZ,Fin.append_left,Fin.append_right] <;> simp [scalarCast,spin12Form,sp1Form,t]
private theorem swapTwo (F : AltCF 2) (u v : CV) : F ![v,u] = -F ![u,v] := by
  have e : ![u,v] ∘ Equiv.swap (0:Fin 2) 1 = ![v,u] := by funext i; fin_cases i <;> simp
  rw [← e]; exact F.map_swap _ (by decide : (0:Fin 2) ≠ 1)
private theorem ordCast (g : Fin 69) (i j : Fin 64) : cfAlt 2 (scalarCast (trForm g)) ![cb i,cb j] = (trOrd g i j : ℂ) := by
  rcases lt_trichotomy i j with h|rfl|h
  · simpa [trOrd,h] using ord_lt g i j h
  · rw [(cfAlt 2 _).map_eq_zero_of_eq ![cb i,cb i] (i := 0) (j := 1) rfl (by decide)]; simp [trOrd]
  · rw [swapTwo _ (cb j) (cb i),ord_lt g j i h]; simp [trOrd,h,not_lt.mpr h.le]
private theorem expandTwo (F : AltCF 2) (u v x y : CV) (a b : ℂ) : F ![u+a•v,x+b•y] = F ![u,x] + b*F ![u,y] + a*F ![v,x] + a*b*F ![v,y] := by
  have e (w : CV) : F ![w,x+b•y] = F ![w,x]+b*F ![w,y] := by
    rw [swapTwo F (x+b•y) w,F.map_vecCons_add,F.map_vecCons_smul,swapTwo F w x,swapTwo F w y]; simp [add_comm]
  rw [F.map_vecCons_add,F.map_vecCons_smul,e,e]; simp [smul_eq_mul]; ring
private theorem scaleTwo (F : AltCF 2) (u v : CV) (a b : ℂ) : F ![a • u,b • v] = a*b*F ![u,v] := by
  rw [F.map_vecCons_smul,swapTwo F (b • v) u,F.map_vecCons_smul,swapTwo F v u]; simp [mul_assoc]
def trRe (g : Fin 69) (i j : Fin 64) := trE i * trE j * (trOrd g (trL i) (trL j) - trD i * trD j * trOrd g (trH i) (trH j))
def trIm (g : Fin 69) (i j : Fin 64) := trE i * trE j * (trD j * trOrd g (trL i) (trH j) + trD i * trOrd g (trH i) (trL j))
theorem trPullEntry (g : Fin 69) (t : IncTuple 2) : cpull splitE 2 (scalarCast (trForm g)) t = (trRe g (t.val 0) (t.val 1) : ℂ) + (trIm g (t.val 0) (t.val 1) : ℂ) * Complex.I := by
  let i := t.val 0; let j := t.val 1
  have he : (fun r => splitE (cb (t.val r))) = ![splitE (cb i),splitE (cb j)] := by funext r; fin_cases r <;> rfl
  rw [cpull_apply,he,splitE_col i,splitE_col j,trCol,trCol,scaleTwo,expandTwo]; simp only [ordCast,trRe,trIm,Int.cast_add,Int.cast_mul,Int.cast_sub]; ring_nf; simp [Complex.I_sq]; ring
end
end E7Spin12Sp1InstantonComplex
