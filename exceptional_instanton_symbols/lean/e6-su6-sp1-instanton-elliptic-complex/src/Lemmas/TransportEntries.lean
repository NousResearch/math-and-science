import Lemmas.TransportColumns
import Lemmas.TransportScalar
namespace E6Su6Sp1InstantonComplex
noncomputable section
abbrev trForm : Fin 38 → Form 2 := Fin.append su6Form sp1Form
def trZ (g : Fin 38) (i j : Fin 40) : ℤ := Fin.append (fun h => su6Entry h i j) (fun q => sp1Entry q i j) g
def trOrd (g : Fin 38) (i j : Fin 40) : ℤ := if i < j then trZ g i j else if j < i then -trZ g j i else 0
private theorem ord_lt (g : Fin 38) (i j : Fin 40) (h : i<j) : cfAlt 2 (scalarCast (trForm g)) ![cb i,cb j] = (trZ g i j : ℂ) := by
  let t : IncTuple 2 := ⟨![i,j],Fin.strictMono_iff_lt_succ.mpr (by intro k; fin_cases k; exact h)⟩
  have he : cb ∘ t.val = ![cb i,cb j] := by funext k; fin_cases k <;> rfl
  rw [←he,cfAlt_apply]; induction g using Fin.addCases (m:=35) (n:=3) <;> simp only [trForm,trZ,Fin.append_left,Fin.append_right] <;> simp [scalarCast,su6Form,sp1Form,t]
private theorem swapTwo (F : AltCF 2) (u v : CV) : F ![v,u] = -F ![u,v] := by
  have e : ![u,v] ∘ Equiv.swap (0:Fin 2) 1 = ![v,u] := by funext i; fin_cases i <;> simp
  rw [← e]; exact F.map_swap _ (by decide : (0:Fin 2) ≠ 1)
private theorem ordCast (g : Fin 38) (i j : Fin 40) : cfAlt 2 (scalarCast (trForm g)) ![cb i,cb j] = (trOrd g i j : ℂ) := by
  rcases lt_trichotomy i j with h|rfl|h
  · simpa [trOrd,h] using ord_lt g i j h
  · rw [(cfAlt 2 _).map_eq_zero_of_eq ![cb i,cb i] (i := 0) (j := 1) rfl (by decide)]; simp [trOrd]
  · rw [swapTwo _ (cb j) (cb i),ord_lt g j i h]; simp [trOrd,h,not_lt.mpr h.le]
private theorem expandTwo (F : AltCF 2) (u v x y : CV) (a b : ℂ) : F ![u+a•v,x+b•y] = F ![u,x] + b*F ![u,y] + a*F ![v,x] + a*b*F ![v,y] := by
  have e (w : CV) : F ![w,x+b•y] = F ![w,x]+b*F ![w,y] := by
    rw [swapTwo F (x+b•y) w,F.map_vecCons_add,F.map_vecCons_smul,swapTwo F w x,swapTwo F w y]; simp [add_comm]
  rw [F.map_vecCons_add,F.map_vecCons_smul,e,e]; simp [smul_eq_mul]; ring
abbrev trL (i : Fin 40) := trLo (ix20 i)
abbrev trH (i : Fin 40) := trHi (ix20 i)
def trRe (g : Fin 38) (i j : Fin 40) := trOrd g (trL i) (trL j) - trEps i * trEps j * trOrd g (trH i) (trH j)
def trIm (g : Fin 38) (i j : Fin 40) := trEps j * trOrd g (trL i) (trH j) + trEps i * trOrd g (trH i) (trL j)
theorem trPullEntry (g : Fin 38) (t : IncTuple 2) : cpull splitE 2 (scalarCast (trForm g)) t = (trRe g (t.val 0) (t.val 1) : ℂ) + (trIm g (t.val 0) (t.val 1) : ℂ) * Complex.I := by
  let i := t.val 0; let j := t.val 1
  have he : (fun r => splitE (cb (t.val r))) = ![splitE (cb i),splitE (cb j)] := by funext r; fin_cases r <;> rfl
  rw [cpull_apply,he,splitE_col i,splitE_col j,expandTwo]; simp only [ordCast,trRe,trIm,Int.cast_add,Int.cast_mul,Int.cast_sub]; ring_nf; simp [Complex.I_sq]; ring
end
end E6Su6Sp1InstantonComplex
