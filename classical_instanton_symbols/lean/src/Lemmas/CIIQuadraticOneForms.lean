import Lemmas.CIIQuadraticDescent
namespace CartanClassicalInstantonSymbols
variable {q : ℕ}
noncomputable def ciiAllOnes (q : ℕ) : Submodule ℂ (CiiInput q → ℂ) := Submodule.span ℂ {f | ∃ ξ : CiiInput q, f = fun x : CiiInput q => ((dotProduct ξ x : ℝ) : ℂ)}
noncomputable def ciiOnes (q : ℕ) : Submodule ℂ (CiiInput q → ℂ) := Submodule.span ℂ {f | ∃ r u, f = ⇑(ciiColor r u)}
noncomputable def ciiRealCoord (i : Fin q × Fin 4) : CiiInput q → ℂ := fun x => (x i : ℂ)
lemma cii_realcoord_mem (i : Fin q × Fin 4) : ciiRealCoord i ∈ ciiAllOnes q := Submodule.subset_span ⟨Pi.single i 1,by funext x; simp [ciiRealCoord,single_dotProduct]⟩
lemma cii_complex_coord_eq (r : Fin 2) (i : Fin q) (s : Fin 2) : ⇑(ciiColor r (i,s)) = let E := fun k => ciiRealCoord (i,k); (!![E 0 + Complex.I • E 1,E 2 + Complex.I • E 3;-E 2 + Complex.I • E 3,E 0 - Complex.I • E 1] : Matrix (Fin 2) (Fin 2) (CiiInput q → ℂ)) r s := by
  fin_cases r <;> fin_cases s <;> funext x <;> apply Complex.ext <;> simp [ciiColor,ciiRealCoord,ciiBlock,rowPack]
lemma cii_real_coord_eq (i : Fin q) (k : Fin 4) : (2:ℂ) • ciiRealCoord (i,k) = let T := fun (r s : Fin 2) => ⇑(ciiColor r (i,s)); ![T 0 0 + T 1 1, -Complex.I • (T 0 0 - T 1 1),T 0 1 - T 1 0,-Complex.I • (T 0 1 + T 1 0)] k := by
  fin_cases k <;> funext x <;> apply Complex.ext <;> simp [ciiColor,ciiRealCoord,ciiBlock,rowPack] <;> ring
lemma cii_ones_span (q : ℕ) : ciiAllOnes q = ciiOnes q := by
  have h (r : Fin 2) (u : Fin q × Fin 2) : ⇑(ciiColor r u) ∈ ciiOnes q := Submodule.subset_span ⟨r,u,rfl⟩
  have realmem (u : Fin q × Fin 4) : ciiRealCoord u ∈ ciiOnes q := by
    obtain ⟨i,k⟩ := u; apply ((ciiOnes q).smul_mem_iff (show (2:ℂ) ≠ 0 by norm_num)).mp; rw [cii_real_coord_eq]; fin_cases k
    · exact (ciiOnes q).add_mem (h _ _) (h _ _)
    · exact (ciiOnes q).smul_mem _ ((ciiOnes q).sub_mem (h _ _) (h _ _))
    · exact (ciiOnes q).sub_mem (h _ _) (h _ _)
    · exact (ciiOnes q).smul_mem _ ((ciiOnes q).add_mem (h _ _) (h _ _))
  apply le_antisymm
  · apply Submodule.span_le.mpr; rintro _ ⟨ξ,rfl⟩; have he : (fun x : CiiInput q => ((dotProduct ξ x : ℝ) : ℂ)) = ∑ u, (ξ u : ℂ) • ciiRealCoord u := by funext x; simp [dotProduct,ciiRealCoord]
    rw [he]; apply Submodule.sum_mem; intro u _; exact (ciiOnes q).smul_mem _ (realmem u)
  · apply Submodule.span_le.mpr; rintro _ ⟨r,⟨i,s⟩,rfl⟩; rw [cii_complex_coord_eq]; fin_cases r <;> fin_cases s
    · exact (ciiAllOnes q).add_mem (cii_realcoord_mem _) ((ciiAllOnes q).smul_mem _ (cii_realcoord_mem _))
    · exact (ciiAllOnes q).add_mem (cii_realcoord_mem _) ((ciiAllOnes q).smul_mem _ (cii_realcoord_mem _))
    · exact (ciiAllOnes q).add_mem ((ciiAllOnes q).neg_mem (cii_realcoord_mem _)) ((ciiAllOnes q).smul_mem _ (cii_realcoord_mem _))
    · exact (ciiAllOnes q).sub_mem (cii_realcoord_mem _) ((ciiAllOnes q).smul_mem _ (cii_realcoord_mem _))
end CartanClassicalInstantonSymbols
