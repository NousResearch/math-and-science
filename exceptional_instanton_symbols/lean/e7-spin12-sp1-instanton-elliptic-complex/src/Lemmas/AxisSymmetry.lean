import Lemmas.AxisTranslate
import Lemmas.AxisDelete
namespace E7Spin12Sp1InstantonComplex
open AxisExterior AxisDelete
noncomputable section
private theorem swapA (a : AltCF 2) (x y : CV) : a ![x,y] = -a ![y,x] := by
  convert a.map_swap ![y,x] (i:=0) (j:=1) (by decide) using 1
  congr 1; funext i; fin_cases i <;> simp
private def pairT (i j : Fin 64) (h : i < j) : IncTuple 2 := ⟨![i,j],Fin.strictMono_iff_lt_succ.mpr (by intro k; fin_cases k; exact h)⟩
private lemma evalLt (g : Fin 69) {i j : Fin 64} (h : i < j) : cfAlt 2 (splitForm g) ![cb i,cb j] = (splitEntry g i j : ℂ) := by
  have H := cfAlt_apply (splitForm g) (pairT i j h)
  have he : cb ∘ (pairT i j h).val = ![cb i,cb j] := by funext k; fin_cases k <;> rfl
  rw [he] at H; exact H
private theorem evalSigned (g : Fin 69) (i j : Fin 64) : cfAlt 2 (splitForm g) ![cb i,cb j] = (splitEntry g i j : ℂ) := by
  rcases lt_trichotomy i j with h|rfl|h
  · exact evalLt g h
  · rw [(cfAlt 2 (splitForm g)).map_eq_zero_of_eq ![cb i,cb i] (i:=0) (j:=1) rfl (by decide)]
    have he := AxisTable.skew g i i
    have hz : splitEntry g i i = 0 := by omega
    simp [hz]
  · rw [swapA,evalLt g h,AxisTable.skew g i j,Int.cast_neg]
theorem axis_base_stable (p : Equiv.Perm (Fin 64)) (hp : ∀ g : Fin 69, ∃ (h : Fin 69) (s : ℤ), ∀ i j, splitEntry g (p i) (p j) = s*splitEntry h i j) : C2a.map (cpull (pLin p) 2).toLinearMap = C2a := by
  let e := cpull (pLin p) 2
  apply Submodule.eq_of_le_of_finrank_le
  · change (Submodule.span ℂ (Set.range splitForm)).map e.toLinearMap ≤ C2a
    rw [Submodule.map_span,Submodule.span_le]
    rintro _ ⟨_,⟨g,rfl⟩,rfl⟩
    obtain ⟨h,s,hg⟩ := hp g
    have he : e (splitForm g) = (s:ℂ) • splitForm h := by
      funext t
      rw [cpull_apply]; simp_rw [pLin_cb]
      have hv : (fun k => cb (p (t.val k))) = ![cb (p (t.val 0)),cb (p (t.val 1))] := by funext k; fin_cases k <;> rfl
      rw [hv,evalSigned,hg,Int.cast_mul]; rfl
    change e (splitForm g) ∈ C2a
    rw [he]; exact C2a.smul_mem _ (Submodule.subset_span ⟨h,rfl⟩)
  · exact (Submodule.equivMapOfInjective e.toLinearMap e.injective C2a).finrank_eq.le
private def steps (i : Fin 64) := (List.finRange 6).filter fun q => i.val.testBit q.val
private def walk (i : Fin 64) (l : List (Fin 6)) := l.foldl (fun j q => AxisTable.flip q j) i
private theorem reached : ∀ i : Fin 64, walk 0 (steps i) = i := by decide +kernel
private theorem orbit (P : Fin 64 → Prop) (h₀ : P 0) (h : ∀ q i, P i → P (AxisTable.flip q i)) (i : Fin 64) : P i := by
  have hw (l : List (Fin 6)) (j : Fin 64) (hj : P j) : P (walk j l) := by
    induction l generalizing j with
    | nil => exact hj
    | cons q l ih => exact ih _ (h q j hj)
  rw [←reached i]; exact hw _ _ h₀
theorem axis_symmetry (i : Fin 64) : Module.finrank ℂ (C2a.map (erase i)) = Module.finrank ℂ (C2a.map (erase 0)) ∧ Module.finrank ℂ (C3a.map (erase i)) = Module.finrank ℂ (C3a.map (erase 0)) ∧ Module.finrank ℂ (C4a.map (erase i)) = Module.finrank ℂ (C4a.map (erase 0)) := by
  apply orbit _ ⟨rfl,rfl,rfl⟩ _ i
  intro q j hj
  obtain ⟨p,hp,hg⟩ := axis_translate q
  have hpj : p j = AxisTable.flip q j := hp j
  rw [←hpj]
  have h2 := axis_base_stable p hg
  have h3 : C3a.map (cpull (pLin p) 3).toLinearMap = C3a := by rw [C3a,cpull_succ,h2]
  have h4 : C4a.map (cpull (pLin p) 4).toLinearMap = C4a := by rw [C4a,cpull_succ,h3]
  exact ⟨(erased_rank p j C2a h2).trans hj.1,(erased_rank p j C3a h3).trans hj.2.1,(erased_rank p j C4a h4).trans hj.2.2⟩
end
end E7Spin12Sp1InstantonComplex
