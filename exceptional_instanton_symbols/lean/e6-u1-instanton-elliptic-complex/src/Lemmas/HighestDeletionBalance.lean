import Lemmas.HighestDeleteKernel
namespace E6InstantonComplex.HB
noncomputable section
abbrev rk {F : Type*} [AddCommGroup F] [Module ℂ F] (S : Submodule ℂ F) := Module.finrank ℂ S
def ideal (j:Fin 7) (d:Bool) := highestIdealThree.map (restrict j d)
private lemma rank_rel (j:Fin 7) (d:Bool) : rk ((restrict j d).ker ⊔ highestIdealThree) + Nat.card (Row j d) = Module.finrank ℂ E + rk (ideal j d) := by
 classical
 let f := restrict j d
 let S := ideal j d
 have h := (S.mkQ.comp f).finrank_range_add_finrank_ker
 have hr : (S.mkQ.comp f).range = ⊤ := LinearMap.range_eq_top.mpr (S.mkQ_surjective.comp (restrict_surj j d))
 rw [hr,finrank_top,LinearMap.ker_comp,Submodule.ker_mkQ] at h
 have hk : S.comap f = highestIdealThree ⊔ f.ker := Submodule.comap_map_eq ..
 rw [hk,sup_comm] at h
 have hs := S.finrank_quotient_add_finrank
 rw [Module.finrank_fintype_fun_eq_card,← Nat.card_eq_fintype_card] at hs
 change rk (f.ker ⊔ highestIdealThree) + Nat.card (Row j d) = Module.finrank ℂ E + rk S
 unfold rk; omega
theorem deletion_balance (j:Fin 7) : rk (highestBlock j).range + Nat.card (Row j true) + rk (ideal j false) = Nat.card (Row j false) + rk (ideal j true) := by
 have h := highestRawRankBalance j
 have h₀ := rank_rel j false; rw [ker_full] at h₀
 have h₁ := rank_rel j true; rw [ker_delete,sup_right_comm] at h₁
 unfold rk at *; lia
end
end E6InstantonComplex.HB
