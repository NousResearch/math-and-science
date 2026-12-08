import Lemmas.SplitDefs
namespace E7Su8InstantonComplex
abbrev QcIx := IncTuple 2 × Fin 63
noncomputable def qcCol (d : Bool) (p : QcIx) : CF 4 := let v := cwedge (Pi.single (p.1.val 0) 1) (cwedge (Pi.single (p.1.val 1) 1) (splitForm p.2)); if d then erase 0 v else v
noncomputable def qcSpace (d : Bool) : Submodule ℂ (CF 4) := if d then C4a.map (erase 0) else C4a
private theorem anti (i j : Fin 70 → ℂ) (v : CF 2) : cwedge i (cwedge j v) = -(cwedge j (cwedge i v)) := by
  funext t
  let rest (a : Fin 4) (b : Fin 3) : IncTuple 2 := ⟨(t.val ∘ a.succAbove) ∘ b.succAbove,(t.property.comp (Fin.strictMono_succAbove a)).comp (Fin.strictMono_succAbove b)⟩
  let pair (a b : Fin 4) (h : a < b) : IncTuple 2 := ⟨![t.val a,t.val b], Fin.strictMono_iff_lt_succ.mpr (by intro k; fin_cases k; exact t.property h)⟩
  have he (a : Fin 4) (b : Fin 3) : rest a b = pair ((a.succAbove (b.succAbove 0))) ((a.succAbove (b.succAbove 1))) ((Fin.strictMono_succAbove a) ((Fin.strictMono_succAbove b) (by decide))) := by apply Subtype.ext; funext k; fin_cases k <;> rfl
  change (∑ a : Fin 4, (-1:ℂ)^a.val * i (t.val a) * ∑ b : Fin 3, (-1:ℂ)^b.val * j (t.val (a.succAbove b)) * v (rest a b)) = -(∑ a : Fin 4, (-1:ℂ)^a.val * j (t.val a) * ∑ b : Fin 3, (-1:ℂ)^b.val * i (t.val (a.succAbove b)) * v (rest a b))
  simp only [Fin.sum_univ_four,Fin.sum_univ_three,he]
  norm_num [Fin.succAbove]; ring
private theorem expand {k : ℕ} (x : Fin 70 → ℂ) (a : CF k) : cwedge x a = ∑ i, x i • cwedge (Pi.single i (1:ℂ)) a := by
  funext t
  simp only [cwedge,LinearMap.coe_mk,AddHom.coe_mk,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro j _
  simp [Pi.single_apply,ite_mul,mul_ite,mul_comm,mul_left_comm,mul_assoc] <;> ring
theorem qc_succ_span {k : ℕ} {I : Type*} (v : I → CF k) : csucc (Submodule.span ℂ (Set.range v)) = Submodule.span ℂ (Set.range (fun p : Fin 70 × I => cwedge (Pi.single p.1 (1:ℂ)) (v p.2))) := by
  apply le_antisymm
  · apply iSup_le; intro x
    rw [Submodule.map_le_iff_le_comap,Submodule.span_le]
    rintro _ ⟨i,rfl⟩
    change cwedge x (v i) ∈ Submodule.span ℂ (Set.range (fun p : Fin 70 × I => cwedge (Pi.single p.1 (1:ℂ)) (v p.2)))
    rw [expand]; apply Submodule.sum_mem; intro j _
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(j,i),rfl⟩)
  · apply Submodule.span_le.mpr; rintro _ ⟨⟨j,i⟩,rfl⟩
    exact Submodule.mem_iSup_of_mem (Pi.single j (1:ℂ)) (Submodule.mem_map_of_mem (Submodule.subset_span ⟨i,rfl⟩))
private theorem full : C4a = Submodule.span ℂ (Set.range (qcCol false)) := by
  let c (i j : Fin 70) (g : Fin 63) := cwedge (Pi.single i 1) (cwedge (Pi.single j 1) (splitForm g))
  have pair (i j : Fin 70) (g : Fin 63) (h : i < j) : c i j g ∈ Submodule.span ℂ (Set.range (qcCol false)) := by
    let a : IncTuple 2 := ⟨![i,j], Fin.strictMono_iff_lt_succ.mpr (by intro k; fin_cases k; exact h)⟩
    exact Submodule.subset_span ⟨(a,g),rfl⟩
  rw [C4a,C3a,C2a,qc_succ_span,qc_succ_span]
  apply le_antisymm
  · apply Submodule.span_le.mpr; rintro _ ⟨⟨i,j,g⟩,rfl⟩
    change c i j g ∈ _
    rcases lt_trichotomy i j with hij|rfl|hji
    · exact pair i j g hij
    · have h := anti (Pi.single i 1) (Pi.single i 1) (splitForm g)
      have hz : c i i g = 0 := by funext t; have hh := congrFun h t; change c i i g t = -(c i i g t) at hh; change c i i g t = 0; linear_combination (1/2:ℂ)*hh
      rw [hz]; exact Submodule.zero_mem _
    · have he : c i j g = -c j i g := anti _ _ _
      rw [he]; exact Submodule.neg_mem _ (pair j i g hji)
  · apply Submodule.span_mono; rintro _ ⟨⟨a,g⟩,rfl⟩; exact ⟨(a.val 0,a.val 1,g),rfl⟩
theorem qc_coord_span (d : Bool) : qcSpace d = Submodule.span ℂ (Set.range (qcCol d)) := by
  cases d
  · exact full
  · change C4a.map (erase 0) = _
    rw [full,Submodule.map_span]; congr 1; ext v; constructor
    · rintro ⟨_,⟨p,rfl⟩,rfl⟩; exact ⟨p,rfl⟩
    · rintro ⟨p,rfl⟩; exact ⟨_,⟨p,rfl⟩,rfl⟩
end E7Su8InstantonComplex
