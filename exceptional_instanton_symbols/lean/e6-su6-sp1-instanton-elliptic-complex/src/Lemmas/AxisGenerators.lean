import Lemmas.AxisCertificate
import Lemmas.TransportAlt
namespace E6Su6Sp1InstantonComplex
private theorem swapA (a : AltCF 2) (x y : CV) : a ![x,y] = -a ![y,x] := by
  convert a.map_swap ![y,x] (i:=0) (j:=1) (by decide) using 1
  congr 1; funext i; fin_cases i <;> simp
private def pairT (i j : Fin 40) (h : i < j) : IncTuple 2 := ⟨![i,j],Fin.strictMono_iff_lt_succ.mpr (by intro k; fin_cases k; exact h)⟩
private lemma evalLt (g : Fin 38) {i j : Fin 40} (h : i < j) : cfAlt 2 (splitForm g) ![cb i,cb j] = (splitEntry g i j : ℂ) := by
  have H := cfAlt_apply (splitForm g) (pairT i j h)
  have he : cb ∘ (pairT i j h).val = ![cb i,cb j] := by funext k; fin_cases k <;> rfl
  rw [he] at H; exact H
private theorem evalSigned (g : Fin 38) (i j : Fin 40) : cfAlt 2 (splitForm g) ![cb i,cb j] = (axisSigned g i j : ℂ) := by
  rcases lt_trichotomy i j with h|rfl|h
  · simpa [axisSigned,h] using evalLt g h
  · rw [(cfAlt 2 (splitForm g)).map_eq_zero_of_eq ![cb i,cb i] (i:=0) (j:=1) rfl (by decide)]; simp [axisSigned]
  · rw [swapA,evalLt g h]; simp [axisSigned,not_lt_of_gt h,h]
theorem axis_gen_mem (q : Fin 3) (e : CV ≃ₗ[ℂ] CV) (hb : ∀ i, e (cb i) = (axisSign q i : ℂ) • cb (axisPerm q i)) (g : Fin 38) : cpull e 2 (splitForm g) ∈ C2a := by
  have he : cpull e 2 (splitForm g) = axisCombine q g splitForm := by
    funext t
    rw [cpull_apply]; simp_rw [hb]; rw [AlternatingMap.map_smul_univ, Fin.prod_univ_two]
    let i := t.val 0; let j := t.val 1
    have hv : (fun k => cb (axisPerm q (t.val k))) = ![cb (axisPerm q i),cb (axisPerm q j)] := by funext k; fin_cases k <;> rfl
    rw [hv,evalSigned]
    have hh := axis_certificate q g i j (t.property (by decide : (0 : Fin 2) < 1))
    change (axisSign q i : ℂ) * (axisSign q j : ℂ) * (axisSigned g (axisPerm q i) (axisPerm q j) : ℂ) = _
    rw [←Int.cast_mul,←Int.cast_mul,hh]
    unfold axisCombine; split_ifs <;> simp [splitForm,i,j]
  rw [he]; have hm (r : Fin 38) : splitForm r ∈ C2a := Submodule.subset_span ⟨r,rfl⟩
  unfold axisCombine; split_ifs <;> repeat first | exact hm _ | apply C2a.neg_mem | apply C2a.add_mem
end E6Su6Sp1InstantonComplex
