import Lemmas.TransportCertDefs
namespace E6Su6Sp1InstantonComplex
noncomputable section
abbrev trP (g : Fin 38) := cpull splitE 2 (scalarCast (trForm g))
abbrev trSc (g : Fin 38) : ℂ := (trA g : ℂ) + (trB g : ℂ) * Complex.I
private theorem trSc_ne (g : Fin 38) : trSc g ≠ 0 := by
  have hd : ∀ (i : Fin 38), trA i ≠ 0 ∨ trB i ≠ 0 := by decide
  intro h; have hr := congrArg Complex.re h; have hi := congrArg Complex.im h
  simp [trSc,Complex.mul_re,Complex.mul_im] at hr hi
  exact (hd g).elim (fun n => n hr) (fun n => n hi)
theorem trPull_of_check (hc : ∀ (g : Fin 38) i j, trOK g i j = true) (g : Fin 38) : trP g = trSc g • (splitForm g + (trMix g : ℂ) • splitForm (trMate g)) := by
  funext t; let i := t.val 0; let j := t.val 1
  have hlt : i < j := t.property (by decide : (0:Fin 2) < 1)
  have he := hc g i j; simp [trOK,not_le.mpr hlt] at he
  unfold trP; rw [trPullEntry]; change (trRe g i j : ℂ) + (trIm g i j : ℂ)*Complex.I = _
  rw [he.1,he.2]; simp [trM,trSc,splitForm,i,j]; ring
private theorem pairing : ∀ g : Fin 38, trMate (trMate g) = g ∧ (trMix g = 0 ∨ trMix (trMate g) = -trMix g ∧ (trMix g = 1 ∨ trMix g = -1)) ∧ ((trMate g).val < 35 ↔ g.val < 35) := by decide
private theorem mem_equiv (hp : ∀ g, trP g = trSc g • (splitForm g + (trMix g : ℂ) • splitForm (trMate g))) (T : Submodule ℂ (CF 2)) (g : Fin 38) (hg : trP g ∈ T) (hm : trP (trMate g) ∈ T) : splitForm g ∈ T := by
  have hx (a : Fin 38) (ha : trP a ∈ T) : splitForm a + (trMix a : ℂ) • splitForm (trMate a) ∈ T := by
    rw [hp a] at ha; simpa [smul_smul,trSc_ne] using T.smul_mem (trSc a)⁻¹ ha
  have h := hx g hg; have h' := hx (trMate g) hm
  obtain ⟨hh,hc,_⟩ := pairing g
  rw [hh] at h'; rcases hc with hz | ⟨hz,hmix⟩
  · simpa [hz] using h
  · rw [hz] at h'
    have he := T.sub_mem h (T.smul_mem (trMix g : ℂ) h')
    have H : splitForm g + (trMix g : ℂ) • splitForm (trMate g) - (trMix g : ℂ) • (splitForm (trMate g) + ((-trMix g : ℤ) : ℂ) • splitForm g) = (2:ℂ) • splitForm g := by rcases hmix with h|h <;> rw [h] <;> push_cast <;> module
    rw [H] at he; simpa [smul_smul] using T.smul_mem ((2:ℂ)⁻¹) he
theorem trSpan (hc : ∀ (g : Fin 38) i j, trOK g i j = true) {I : Type*} (idx : I → Fin 38) (hm : ∀ a, trMate (idx a) ∈ Set.range idx) : Submodule.span ℂ (Set.range (trP ∘ idx)) = Submodule.span ℂ (Set.range (splitForm ∘ idx)) := by
  let P := Submodule.span ℂ (Set.range (trP ∘ idx)); let S := Submodule.span ℂ (Set.range (splitForm ∘ idx))
  have hp := trPull_of_check hc
  have hP (i : I) : trP (idx i) ∈ P := Submodule.subset_span (Set.mem_range_self i)
  have hS (i : I) : splitForm (idx i) ∈ S := Submodule.subset_span (Set.mem_range_self i)
  apply le_antisymm <;> apply Submodule.span_le.mpr
  · rintro _ ⟨i,rfl⟩; obtain ⟨j,hj⟩ := hm i; change trP (idx i) ∈ S; rw [hp,←hj]
    exact S.smul_mem _ (S.add_mem (hS i) (S.smul_mem _ (hS j)))
  · rintro _ ⟨i,rfl⟩; obtain ⟨j,hj⟩ := hm i
    exact mem_equiv hp P _ (hP i) (hj ▸ hP j)
theorem trSpan_full (hc : ∀ (g : Fin 38) i j, trOK g i j = true) : Submodule.span ℂ (Set.range trP) = C2a := trSpan hc id (fun i => ⟨_,rfl⟩)
theorem trSpan_su (hc : ∀ (g : Fin 38) i j, trOK g i j = true) : Submodule.span ℂ (Set.range (trP ∘ Fin.castAdd 3)) = C2s := by
  apply trSpan hc (Fin.castAdd 3); intro i
  have h := ((pairing (Fin.castAdd 3 i)).2.2).mpr i.isLt
  exact ⟨⟨_,h⟩,rfl⟩
end
end E6Su6Sp1InstantonComplex
