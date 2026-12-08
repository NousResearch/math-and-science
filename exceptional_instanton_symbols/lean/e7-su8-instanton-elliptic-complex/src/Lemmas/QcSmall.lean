import Lemmas.QcTri
namespace E7Su8InstantonComplex
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
abbrev qcMk (a b : Fin 70) (g : Fin 63) (h : a<b := by decide) : QcIx := (qcPair a b h,g)
private def x1 : Fin 1 → QcIx := ![qcMk 35 36 13]
private def s1 : Fin 1 → IncTuple 4 := ![qcFour 35 36 47 50]
private def x3 : Fin 3 → QcIx := ![qcMk 35 44 13,qcMk 36 41 13,qcMk 37 40 13]
private def s3 : Fin 3 → IncTuple 4 := ![qcFour 35 44 47 50,qcFour 36 41 47 50,qcFour 37 40 47 50]
private def x4a : Fin 4 → QcIx := ![qcMk 34 35 13,qcMk 35 50 19,qcMk 35 40 24,qcMk 35 36 28]
private def s4a : Fin 4 → IncTuple 4 := ![qcFour 34 35 45 51,qcFour 23 35 37 50,qcFour 13 35 37 40,qcFour 13 35 36 41]
private def x4b : Fin 4 → QcIx := ![qcMk 35 36 10,qcMk 35 37 11,qcMk 35 38 12,qcMk 35 39 13]
private def s4b : Fin 4 → IncTuple 4 := ![qcFour 35 36 49 51,qcFour 35 37 49 50,qcFour 35 38 48 50,qcFour 35 39 47 50]
private theorem both {n} (w : QcWeight) (x : Fin n → QcIx) (s : Fin n → IncTuple 4) (hc : qcSrc (qcPack w) = List.ofFn (fun i => qcRaw (x i))) (hw : ∀ i, qcSource (x i) = w) (hd : ∀ d i, qcZ4 d (qcRaw (x i)) (s i) ≠ 0) (ho : ∀ d i j, i < j → qcZ4 d (qcRaw (x j)) (s i) = 0) (d : Bool) : Module.finrank ℂ (qcBlock d w) = n := qc_triangular_rank d w x s hc hw (hd d) (ho d)
theorem qc_small_ranks (d : Bool) : Module.finrank ℂ (qcBlock d ![0,1,1,2,2,3,3,4]) = 1 ∧ Module.finrank ℂ (qcBlock d ![0,1,2,2,2,2,3,4]) = 3 ∧ Module.finrank ℂ (qcBlock d ![1,1,1,1,2,3,3,4]) = 4 ∧ Module.finrank ℂ (qcBlock d ![0,1,1,2,3,3,3,3]) = 4 := by
  refine ⟨both _ x1 s1 ?_ ?_ ?_ ?_ d,both _ x3 s3 ?_ ?_ ?_ ?_ d,both _ x4a s4a ?_ ?_ ?_ ?_ d,both _ x4b s4b ?_ ?_ ?_ ?_ d⟩ <;> decide +kernel
end E7Su8InstantonComplex
