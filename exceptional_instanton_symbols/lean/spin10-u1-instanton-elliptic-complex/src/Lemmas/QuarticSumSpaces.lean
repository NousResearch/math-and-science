import Lemmas.QuarticMaskRank
import Lemmas.QuarticGroupSpec
import Lemmas.QuarticAscending
import Lemmas.QuarticCanonOrbit
namespace Spin10InstantonComplex.WQ
noncomputable section
attribute [local irreducible] keys
set_option maxRecDepth 4096
private def joint {M : Type*} [AddCommGroup M] [Module ℂ M] (F : ℕ → Submodule ℂ M) : List ℕ → Submodule ℂ M
  | [] => ⊥
  | b::bs => F b ⊔ joint F bs
private theorem joint_le {M : Type*} [AddCommGroup M] [Module ℂ M] (F : ℕ → Submodule ℂ M) (bs : List ℕ) (S : Submodule ℂ M) (h : ∀ b ∈ bs, F b ≤ S) : joint F bs ≤ S := by
  induction bs with
  | nil => exact bot_le
  | cons b bs ih => exact sup_le (h b List.mem_cons_self) (ih (fun c hc => h c (List.mem_cons_of_mem _ hc)))
private theorem le_joint {M : Type*} [AddCommGroup M] [Module ℂ M] (F : ℕ → Submodule ℂ M) {b : ℕ} (bs : List ℕ) (h : b ∈ bs) : F b ≤ joint F bs := by
  induction bs with
  | nil => contradiction
  | cons c cs ih => rcases List.mem_cons.mp h with rfl|hs; exact le_sup_left; exact (ih hs).trans le_sup_right
private theorem joint_map {M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N] (T : M →ₗ[ℂ] N) (F : ℕ → Submodule ℂ M) (bs : List ℕ) : (joint F bs).map T = joint (fun b => (F b).map T) bs := by
  induction bs with
  | nil => exact Submodule.map_bot _
  | cons b bs ih => simp only [joint,Submodule.map_sup,ih]
private theorem joint_rank {I : Type*} [Fintype I] (tag : I → ℕ) (F : ℕ → Submodule ℂ (I → ℂ))
    (support : ∀ b i, tag i ≠ b → ∀ v ∈ F b, v i = 0) (bs : List ℕ) (hn : bs.Nodup) :
    Module.finrank ℂ (joint F bs) = (bs.map (fun b => Module.finrank ℂ (F b))).sum := by
  induction bs with
  | nil => exact finrank_bot ℂ (I → ℂ)
  | cons b bs ih =>
    obtain ⟨hb,ht⟩ := List.nodup_cons.mp hn
    have hd : Disjoint (F b) (joint F bs) := by
      apply Submodule.disjoint_def.mpr
      intro v hv₁ hv₂; funext i
      by_cases he : tag i = b
      · let P := (LinearMap.proj (R := ℂ) (φ := fun _ : I => ℂ) i).ker
        have hs : joint F bs ≤ P := joint_le F bs P (fun c hc x hx => support c i (fun e => hb ((he.symm.trans e) ▸ hc)) x hx)
        exact hs hv₂
      · exact support b i he v hv₁
    have hc := Submodule.finrank_sup_add_finrank_inf_eq (F b) (joint F bs)
    rw [hd.eq_bot,finrank_bot,Nat.add_zero,ih ht] at hc
    exact hc
private theorem joint_blocks : joint QOrbit.block keys = splitTail 2 := by
  rw [walsh_tail_spans]; apply le_antisymm
  · refine joint_le QOrbit.block keys (Submodule.span ℂ (Set.range (wTailC 2))) ?_
    intro w _; exact Submodule.span_mono (Set.image_subset_range (wTailC 2) {g | weightTail 2 g = w})
  · apply Submodule.span_le.mpr
    rintro _ ⟨g,rfl⟩
    have hb (w : ℕ) : QOrbit.block w ≤ joint QOrbit.block keys := by
      by_cases h : w ∈ keys
      · exact le_joint QOrbit.block keys h
      · rw [QOrbit.block_ascending]; apply Submodule.span_le.mpr
        rintro _ ⟨j,hj,rfl⟩; exact False.elim (h (hj.2 ▸ asc_weight_mem j hj.1))
    apply hb (weightTail 2 g)
    exact Submodule.subset_span ⟨g,rfl,rfl⟩
private theorem block_supp (b : ℕ) (i : IncTuple 4) (h : weightRow i ≠ b) (v : CF 4) (hv : v ∈ QOrbit.block b) : v i = 0 := by
  let P := (LinearMap.proj (R := ℂ) (φ := fun _ : IncTuple 4 => ℂ) i).ker
  have hs : QOrbit.block b ≤ P := by
    apply Submodule.span_le.mpr
    rintro _ ⟨g,hg,rfl⟩
    change ((walshZ 2 g i : ℤ) : ℂ) = 0
    have hz : walshZ 2 g i = 0 := by by_contra hn; exact h ((weightRow_support 2 g i hn).trans hg)
    simp [hz]
  exact hs hv
private def dims (w : ℕ) := (Module.finrank ℂ (QOrbit.block w), Module.finrank ℂ ((QOrbit.block w).map (delProj 4)))
private theorem dims_rp (w : ℕ) : dims w = rp w := by
  have E : QOrbit.block w = QOrbit.space 2 {g | g ∈ groups w} := by
    rw [QOrbit.block_ascending]; congr 1; ext g; exact (mem_groups_iff w g).symm
  unfold dims; rw [E]; exact (mask_block_rank (groups w)).symm
private theorem pair_sum (bs : List ℕ) : (bs.map dims).sum = ((bs.map (fun b => (dims b).1)).sum,(bs.map (fun b => (dims b).2)).sum) := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp only [List.map_cons,List.sum_cons,ih]; rfl
/-- The certified rank totals are the dimensions of the actual quartic ideal and its coordinate deletion. -/
theorem quartic_ideal_pair : (Module.finrank ℂ (splitTail 2), Module.finrank ℂ ((splitTail 2).map (delProj 4))) = (20803,19409) := by
  have hm : keys.map dims = keys.map (rp ∘ canon) := by
    apply List.map_congr_left; intro w hw
    obtain ⟨g,rfl⟩ := key_has_col hw
    exact (canon_orbit g).trans (dims_rp _)
  have hf := joint_rank weightRow QOrbit.block block_supp keys keys_nodup
  have hd := joint_rank (fun i : DelRow 4 => weightRow (delLift i)) (fun b => (QOrbit.block b).map (delProj 4)) (by
    intro b i hi v hv; obtain ⟨u,hu,rfl⟩ := hv; exact block_supp b _ hi u hu) keys keys_nodup
  have dj := (joint_map (delProj 4) QOrbit.block keys).symm.trans (congrArg (fun S : Submodule ℂ (CF 4) => S.map (delProj 4)) joint_blocks)
  have df := (congrArg (fun S : Submodule ℂ (CF 4) => Module.finrank ℂ S) joint_blocks).symm.trans hf
  have dd := (congrArg (fun S : Submodule ℂ (DelRow 4 → ℂ) => Module.finrank ℂ S) dj).symm.trans hd
  exact ((congrArg₂ Prod.mk df dd).trans (pair_sum keys).symm).trans ((congrArg List.sum hm).trans numeric_all_keys)
end
end Spin10InstantonComplex.WQ
