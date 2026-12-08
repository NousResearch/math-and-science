import Lemmas.DeleteEquiv
namespace F4Sp3Sp1InstantonComplex
private noncomputable def missTuple (i : Fin 28) (k : ℕ) : MissT i k ≃ {t : Fin k → Fin 27 // StrictMono t} where
  toFun t := ⟨fun j => i.succAboveOrderIso.symm ⟨t.val.val j,by simpa using (show t.val.val j ≠ i from fun h => t.property ⟨j,h⟩)⟩, fun _ _ h => i.succAboveOrderIso.symm.strictMono (t.val.property h)⟩
  invFun t := ⟨⟨i.succAbove ∘ t.val,(Fin.strictMono_succAbove i).comp t.property⟩,by rintro ⟨j,h⟩; exact i.succAbove_ne _ h⟩
  left_inv t := by apply Subtype.ext; apply Subtype.ext; funext j; exact congrArg Subtype.val (i.succAboveOrderIso.apply_symm_apply ⟨t.val.val j,by simpa using (show t.val.val j ≠ i from fun h => t.property ⟨j,h⟩)⟩)
  right_inv t := by apply Subtype.ext; funext j; exact i.succAboveOrderIso.symm_apply_apply (t.val j)
private noncomputable def eraseKerEquiv (i : Fin 28) (k : ℕ) : (erase (k:=k+1) i).ker ≃ₗ[ℂ] (HasT i k → ℂ) where
  toFun b t := b.val t.val
  invFun v := ⟨fun t => if h : hasI i t then v ⟨t,h⟩ else 0, by ext t; change (if hasI i t then 0 else (if h : hasI i t then _ else 0)) = 0; split <;> simp_all⟩
  left_inv b := by
    apply Subtype.ext; funext t; by_cases h : hasI i t
    · simp [h]
    · have hh := congrFun (LinearMap.mem_ker.mp b.property) t
      change (if hasI i t then 0 else b.val t) = 0 at hh
      simp [h] at hh ⊢; exact hh.symm
  right_inv v := by funext t; simp [t.property]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
theorem erase_kernel_dim (i : Fin 28) (k : ℕ) : Module.finrank ℂ (LinearMap.ker (erase (k:=k+1) i)) = Nat.choose 27 k := by
  classical
  obtain ⟨e,_⟩ := deletion_equiv i k
  rw [(eraseKerEquiv i k).finrank_eq,Module.finrank_pi,Fintype.card_congr e,Fintype.card_congr (missTuple i k),Fintype.card_congr (tupleSetEquiv 27 k), Fintype.card_finset_len, Fintype.card_fin]
end F4Sp3Sp1InstantonComplex
