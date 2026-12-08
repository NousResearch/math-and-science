import Lemmas.DeletedAltEntry
namespace Spin10InstantonComplex
noncomputable section

def delPerm (a : Fin 32) : Equiv.Perm (Fin 32) := ⟨(· ^^^ a),(· ^^^ a),delXor_invol a,delXor_invol a⟩
def delChange (a : Fin 32) : CV ≃ₗ[ℂ] CV := LinearEquiv.funCongrLeft ℂ ℂ (delPerm a)
theorem delChange_axis (a i : Fin 32) : delChange a (axis i) = axis (i ^^^ a) := by
  funext j
  change axis i (j ^^^ a) = axis (i ^^^ a) j
  have h : (j ^^^ a) = i ↔ j = (i ^^^ a) := by constructor <;> rintro rfl <;> rw [delXor_invol]
  simp [axis,Pi.single_apply,h]
theorem delCov_axis (a i : Fin 32) : covPull (delChange a) (axis i) = axis (i ^^^ a) := by
  funext j
  change evalCov (axis i) (delChange a (axis j)) = _
  rw [delChange_axis,evalCov_axis]; exact congrFun (delChange_axis a i) j

theorem delPull_column (a : Fin 32) (s : SG) : tuplePull (delChange a) 2 (splitColumn s) = (delChar (delProfile s) a : ℂ) • splitColumn s := by
  funext t
  rw [← tupleAlt_eval 2 (tuplePull _ _ _) t]
  simp only [tuplePull,LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  change tupleAlt 2 (splitColumn s) (fun j => delChange a (axis (t.val j))) = (delChar (delProfile s) a : ℂ) * splitColumn s t
  have he : (fun j => delChange a (axis (t.val j))) = ![axis ((t.val 0) ^^^ a),axis ((t.val 1) ^^^ a)] := by funext j; fin_cases j <;> apply delChange_axis
  rw [he,delAlt_entry,delEntry_xor,Int.cast_mul,delEntry_base]

theorem delPull_two (a : Fin 32) : splitTwo.map (tuplePull (delChange a) 2).toLinearMap = splitTwo := by
  let E := tuplePull (delChange a) 2
  apply Submodule.eq_of_le_of_finrank_le _ ((E.submoduleMap splitTwo).finrank_eq.le)
  have hh : splitTwo = Submodule.span ℂ (Set.range splitColumn) := splitTail_span_columns 0
  rw [hh,Submodule.map_span]
  apply Submodule.span_le.mpr
  rintro _ ⟨_,⟨s,rfl⟩,rfl⟩
  change tuplePull (delChange a) 2 (splitColumn s) ∈ Submodule.span ℂ (Set.range splitColumn)
  rw [delPull_column]; exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self s))

theorem delPull_tail (a : Fin 32) (n : ℕ) : (splitTail n).map (tuplePull (delChange a) (n+2)).toLinearMap = splitTail n := by
  induction n with
  | zero => exact delPull_two a
  | succ n ih => change (Submodule.span _ _).map _ = _; rw [tuplePull_step,ih]; rfl

theorem delPull_ideal (a : Fin 32) (k : ℕ) : (splitIdeal k).map (tuplePull (delChange a) k).toLinearMap = splitIdeal k := by
  match k with
  | 0 | 1 => exact Submodule.map_bot _
  | n+2 => exact delPull_tail a n

theorem deleted_axis_congr (k : ℕ) (a : Fin 32) : Module.finrank ℂ (CF (k+1) ⧸ splitAug k (axis a)) = Module.finrank ℂ (CF (k+1) ⧸ splitAug k (axis 0)) := by
  symm
  apply (Submodule.Quotient.equiv _ _ (tuplePull (delChange a) (k+1)) ?_).finrank_eq
  rw [splitAug,Submodule.map_sup,delPull_ideal,tuplePull_range,delCov_axis,delXor_zero]; rfl
end
end Spin10InstantonComplex
