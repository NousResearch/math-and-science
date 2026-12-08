import Lemmas.FullQuarticAssembly
namespace E8So16InstantonComplex
namespace Central
noncomputable section
abbrev W : Weight 4 := fun _ => 2
abbrev Space := CF 4
abbrev Filter := rowFilter (quarticKeep false W)
abbrev I := (splitIdeal 4).map Filter
abbrev T (m : Fin 128) := (pullForms (xorChange m) 4).toLinearMap
lemma xor_central (m : Fin 128) : xorWeight m W = W := by funext i; simp [xorWeight,W]
lemma filter_comm (m : Fin 128) : (T m).comp Filter = Filter.comp (T m) := by
  apply mono_filter (xorChange m) (xorPerm m) (fun _ => 1)
  · intro i; rw [one_smul]; exact xorChange_basis m i
  · intro t; simpa only [xor_central] using xor_keep m W t
lemma stable (m : Fin 128) : I.map (T m) = I := by
  rw [← Submodule.map_comp,filter_comm,Submodule.map_comp,pullForms_ideal _ (xor_splitIdeal_two m)]
open private decode from Lemmas.XorCoordinates
lemma idx_add (m n i : Fin 128) : xorIdx m (xorIdx n i) = xorIdx (xorIdx m n) i := by
  change unmask (splitMask (xorIdx n i) ^^^ splitMask m) = unmask (splitMask i ^^^ splitMask (xorIdx m n)); rw [xorIdx_mask,xorIdx_mask,Nat.xor_assoc]
lemma coord_add (m n : Fin 128) (u : CV) : xorChange n (xorChange m u) = xorChange (xorIdx m n) u := by funext i; change u (xorIdx m (xorIdx n i)) = _; rw [idx_add]; rfl
lemma T_add (m n) (u : Space) : T m (T n u) = T (xorIdx m n) u := by
  let f := (altCoords 4).symm u
  change altCoords 4 (((altCoords 4).symm (altCoords 4 (f.compLinearMap _))).compLinearMap _) = altCoords 4 (f.compLinearMap _)
  rw [LinearEquiv.symm_apply_apply]; apply congrArg; apply AlternatingMap.ext; intro v
  simp only [AlternatingMap.compLinearMap_apply]; change f (fun j => xorChange n (xorChange m (v j))) = _; simp_rw [coord_add]; rfl
lemma T_zero (u : Space) : T 0 u = u := by
  have hz : splitMask 0 = 0 := by decide +kernel
  have he (v : CV) : xorChange 0 v = v := by funext i; change v (xorIdx 0 i) = _; simp only [xorIdx,hz,Nat.xor_zero,decode]
  let f := (altCoords 4).symm u
  change altCoords 4 (f.compLinearMap _) = u
  rw [← (altCoords 4).apply_symm_apply u]; apply congrArg; apply AlternatingMap.ext; intro v
  simp only [AlternatingMap.compLinearMap_apply]; change f (fun j => xorChange 0 (v j)) = f v; simp only [he]
theorem literal_action : qRank false W = Module.finrank ℂ I ∧ (∀ m, I.map (T m) = I) ∧ (∀ m n (u : Space), T m (T n u) = T (xorIdx m n) u) := ⟨quartic_rank_filtered _ _,stable,T_add⟩
end
end Central
end E8So16InstantonComplex
