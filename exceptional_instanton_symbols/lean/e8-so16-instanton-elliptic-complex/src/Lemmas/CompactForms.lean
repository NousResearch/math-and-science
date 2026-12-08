import Lemmas.AxisSymmetry
namespace E8So16InstantonComplex
open private pv both from Lemmas.AxisSymmetry
noncomputable section
private def mkRoot (k : Fin 28) (t : Fin 4) : Fin 120 := ⟨8+4*k.val+t.val,by omega⟩
private lemma idx (k : Fin 28) (t : Fin 4) : ¬ (mkRoot k t).val < 8 ∧ ((mkRoot k t).val - 8)/4 = k.val ∧ ((mkRoot k t).val - 8)%4 = t.val := by simp [mkRoot]; omega
private lemma roots (k : Fin 28) (t : Fin 4) (x y : ℕ) : splitOp (mkRoot k t) x y = (let p := pairs28.getD k.val (0,1); match t.val with | 0 => quadElem true p.1 false p.2 x y | 1 => quadElem true p.2 false p.1 x y | 2 => quadElem true p.1 true p.2 x y | _ => quadElem false p.1 false p.2 x y) := by simp only [splitOp,(idx k t).1,ite_false,(idx k t).2.1,(idx k t).2.2]; fin_cases t <;> rfl
private def raw (g : Fin 120) (i j : Fin 128) : ℂ := (symEntry g (splitMask i) (splitMask j) : ℂ)
private def mix {M : Type} [AddCommGroup M] [Module ℂ M] (f : Fin 120 → M) (g : Fin 120) : M := if g.val < 8 then Complex.I • f g else let k : Fin 28 := ⟨(g.val-8)/4,by omega⟩; let v := fun t => f (mkRoot k t); match (g.val-8)%4 with | 0 => v 0 - v 1 | 1 => Complex.I • (v 0 + v 1) | 2 => v 2 + v 3 | _ => Complex.I • (v 2 - v 3)
private lemma mix_entry (g : Fin 120) (i j : Fin 128) : mix (fun g' => raw g' i j) g = compactK g (splitMask i) (splitMask j) := by
  by_cases hg : g.val < 8
  · simp only [mix,hg,ite_true,raw,symEntry,splitOp,compactK,so16FockEntry]; split_ifs <;> simp <;> ring
  · simp only [mix,hg,ite_false,raw,symEntry,roots,compactK,so16FockEntry]
    have hb := Nat.mod_lt (g.val-8) (by decide : 0 < 4)
    generalize he : (g.val-8)%4 = n at *
    interval_cases n <;> norm_num <;> ring
private lemma rawEval (g : Fin 120) (i j : Fin 128) : ((altCoords 2).symm (splitForm g)) (csBasis ∘ ![i,j]) = raw g i j := by
  by_cases h : i = j
  · subst j; have hv := symEntry_skew g i i
    have hz : symEntry g (splitMask i) (splitMask i) = 0 := by omega
    simp only [raw,hz,Int.cast_zero]; apply AlternatingMap.map_eq_zero_of_eq _ _ (i:=0) (j:=1) rfl (by decide)
  · exact both i j h g
def compactForm (g : Fin 120) : CF 2 := mix splitForm g
lemma compactForm_mem (g : Fin 120) : compactForm g ∈ splitIdeal 2 := by
  have h (u : Fin 120) : splitForm u ∈ splitIdeal 2 := Submodule.subset_span (Set.mem_range_self u)
  unfold compactForm mix; split
  · exact Submodule.smul_mem _ _ (h _)
  · dsimp only; split <;> first | exact Submodule.sub_mem _ (h _) (h _) | exact Submodule.add_mem _ (h _) (h _) | exact Submodule.smul_mem _ _ (Submodule.add_mem _ (h _) (h _)) | exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (h _) (h _))
lemma compactForm_eval (g : Fin 120) (i j : Fin 128) : ((altCoords 2).symm (compactForm g)) (csBasis ∘ ![i,j]) = compactK g (splitMask i) (splitMask j) := by
  rw [← mix_entry]; unfold compactForm mix; split
  · simp [rawEval]
  · dsimp only; split <;> simp [rawEval] <;> ring
end
end E8So16InstantonComplex
