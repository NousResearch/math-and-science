import Lemmas.AltCF
import Lemmas.CoordinateIdealSucc
namespace F4Sp3Sp1InstantonComplex
noncomputable section
private theorem swapA (a : AltCF 2) (x y : CV) : a ![x,y] = -a ![y,x] := by
  convert a.map_swap ![y,x] (i:=0) (j:=1) (by decide) using 1
  congr 1; funext i; fin_cases i <;> simp
def bilCF (a : CF 2) : CV →ₗ[ℂ] CV →ₗ[ℂ] ℂ := LinearMap.mk₂ ℂ (fun x y => cfAlt 2 a ![x,y]) (fun x y z => (cfAlt 2 a).map_vecCons_add _ x y) (fun c x y => (cfAlt 2 a).map_vecCons_smul _ c x) (by intro x y z; rw [swapA, (cfAlt 2 a).map_vecCons_add,neg_add,←swapA,←swapA]) (by intro c x y; rw [swapA, (cfAlt 2 a).map_vecCons_smul,←smul_neg,←swapA])
def signedZ (g : Fin 24) (i j : Fin 28) : ℤ := if i < j then realZ g i j else if j < i then -realZ g j i else 0
private def pairT (i j : Fin 28) (h : i<j) : IncTuple 2 := ⟨![i,j],Fin.strictMono_iff_lt_succ.mpr (by intro k; fin_cases k; exact h)⟩
private lemma bil_lt (g : Fin 24) (i j : Fin 28) (h : i<j) : (pscale (ix14 i) : ℂ) * (pscale (ix14 j) : ℂ) * bilCF (scalarCast (realForms g)) (cb i) (cb j) = (realZ g i j : ℂ) := by
  have H := cfAlt_apply (scalarCast (realForms g)) (pairT i j h)
  have he : cb ∘ (pairT i j h).val = ![cb i,cb j] := by funext k; fin_cases k <;> rfl
  rw [he] at H; change cfAlt 2 _ _ = _ at H
  change _ * _ * cfAlt 2 _ ![cb i,cb j] = _; rw [H]
  change _ * _ * ((realForms g (pairT i j h) : ℝ) : ℂ) = _
  have h' := real_scaled_forms g (pairT i j h)
  change pscale (ix14 i) * pscale (ix14 j) * realForms g (pairT i j h) = (realZ g i j : ℝ) at h'
  exact_mod_cast h'
theorem bil_signedZ (g : Fin 24) (i j : Fin 28) : (pscale (ix14 i) : ℂ) * (pscale (ix14 j) : ℂ) * bilCF (scalarCast (realForms g)) (cb i) (cb j) = (signedZ g i j : ℂ) := by
  rcases lt_trichotomy i j with h|rfl|h
  · simpa [signedZ,h] using bil_lt g i j h
  · have H := (cfAlt 2 (scalarCast (realForms g))).map_eq_zero_of_eq ![cb i,cb i] (i:=0) (j:=1) rfl (by decide)
    change bilCF _ _ _ = 0 at H; rw [H,mul_zero]; simp [signedZ]
  · have H := bil_lt g j i h
    have H' := swapA (cfAlt 2 (scalarCast (realForms g))) (cb i) (cb j)
    change bilCF _ _ _ = -bilCF _ _ _ at H'
    rw [H',mul_neg,mul_comm (pscale (ix14 i) : ℂ),H]; simp [signedZ,not_lt_of_gt h,h]
end
end F4Sp3Sp1InstantonComplex
