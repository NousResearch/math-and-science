import Lemmas.DiagonalIntegerModel
import Lemmas.DiagonalBlockModel
namespace F4InstantonComplex.FrameCert.Diag
noncomputable section
abbrev SM (h : Fin 32) := Matrix (blockIx 2 h) (blockIx 2 h) ℤ
def sampleMat (h : Fin 32) (k : Fin 7) : SM h := fun i j => evalC k.val (coeffs h.val (code i.val) (code j.val))
def sampleA (h : Fin 32) (k : Fin 7) : ℤ := let t : ℤ := k.val; let q := 1+3*t^2; let l := if h.val<16 then 1+t else if h.val<24 then -1+t else -2*t; if h.val<8 then 216*q else 432*q-162*l^2
def sampleB (h : Fin 32) (k : Fin 7) : ℤ := let t : ℤ := k.val; let q := 1+3*t^2; let l := if h.val<16 then 1+t else if h.val<24 then -1+t else -2*t; if h.val<8 then 504*q else 336*q+126*l^2
def sampleOK (h : Fin 32) (k : Fin 7) : Prop := by
  classical
  let C := sampleMat h k; let a := sampleA h k; let b := sampleB h k
  let Y := (a+b) • C - C*C
  exact if h.val=0 then C=0 else C*Y=(a*b) • C ∧ Y.trace=8*a*b
abbrev comp3 : Form 3 →ₗ[ℝ] Form 3 := (192 : ℝ) • LinearMap.id - (32 : ℝ) • frame3 + frame3.comp frame3
def axis (l : Fin 2) : Fin 26 := l.castLE (by decide)
abbrev unitW (l : Fin 2) := wedge1 (k:=2) (eVec (axis l))
def columnShape (l : Fin 2) (p : IncTuple 2) : Prop :=
  let v := push (axis l) (code p)
  if v.1=0 then unitW l (formUnit p) = 0 else ∃ u : IncTuple 3, code3 u = v.2 ∧ grade u = grade p ∧ tripleScale u = scale (axis l) * pairScale p ∧ unitW l (formUnit p) = (v.1:ℝ) • formUnit u
end
end F4InstantonComplex.FrameCert.Diag
