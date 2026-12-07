import Mathlib
open Finset
namespace SRSegre
variable {F : Type} [Field F]
noncomputable def slope (f : Fˣ → F) (i j : Fˣ) : F := (f j - f i) / ((j:F) - i)
theorem diff {i j : Fˣ} (hne : i ≠ j) : (i:F) - j ≠ 0 := sub_ne_zero.mpr (fun e => hne (Units.ext e))
theorem swap (f : Fˣ → F) (i j : Fˣ) : slope f j i = slope f i j := by
  unfold slope; rw [← neg_sub (f j) (f i), ← neg_sub (j:F) (i:F), neg_div_neg_eq]
variable [Fintype F] [DecidableEq F]
theorem common (a : F) : (∏ x ∈ (univ : Finset F).erase a, (x-a)) = ∏ u : Fˣ, (u:F) := by
  apply prod_bij (fun x hx => Units.mk0 (x-a) (sub_ne_zero.mpr (mem_erase.mp hx).1))
  · simp
  · intro x hx y hy e; simpa using congrArg (fun u : Fˣ => (u:F)) e
  · intro u _; refine ⟨(u:F)+a, by simp [u.ne_zero], ?_⟩; apply Units.ext; simp
  · simp
theorem ordinate (i : Fˣ) : (-(i:F)) * (∏ k ∈ (univ : Finset Fˣ).erase i, ((k:F)-i)) = ∏ u : Fˣ, (u:F) := by
  rw [← common (i:F)]
  have hz : (0:F) ∈ (univ : Finset F).erase (i:F) := mem_erase.mpr ⟨i.ne_zero.symm, mem_univ _⟩
  rw [← mul_prod_erase _ (fun x : F => x - (i:F)) hz, zero_sub]
  congr 1
  apply prod_bij (fun (k : Fˣ) _ => (k:F))
  · intro k hk; simp only [mem_erase, mem_univ, and_true] at *; exact ⟨k.ne_zero, fun e => hk (Units.ext e)⟩
  · intro _ _ _ _ e; exact Units.ext e
  · intro x hx; have hx0 := (mem_erase.mp hx).1; have hxi := (mem_erase.mp (mem_erase.mp hx).2).1
    exact ⟨Units.mk0 x hx0, mem_erase.mpr ⟨fun e => hxi (congrArg Units.val e), mem_univ _⟩, rfl⟩
  · simp
theorem part {ι : Type} [DecidableEq ι] (s : Finset ι) (m : ι → F) (hinj : Set.InjOn m ↑s) {j : ι} (hj : j ∈ s) : (∏ x ∈ (s.image m)ᶜ, (x-m j)) * (∏ k ∈ s.erase j, (m k-m j)) = ∏ x ∈ (univ : Finset F).erase (m j), (x-m j) := by
  let E := (s.erase j).image m
  have hi : Set.InjOn m ↑(s.erase j) := hinj.mono (by intro k hk; exact (mem_erase.mp hk).2)
  rw [← prod_image (f := fun x => x-m j) hi]
  have hd : Disjoint (s.image m)ᶜ E := disjoint_left.mpr (by intro x hx he; obtain ⟨k,hk,rfl⟩ := mem_image.mp he; exact (mem_compl.mp hx) (mem_image.mpr ⟨k,(mem_erase.mp hk).2,rfl⟩))
  rw [← prod_union hd]
  apply prod_congr _ (fun _ _ => rfl)
  ext x
  simp only [mem_union,mem_compl,mem_erase,mem_univ,and_true]
  constructor
  · rintro (hn|he) e
    · exact hn (e ▸ mem_image_of_mem m hj)
    · obtain ⟨k,hk,hx⟩ := mem_image.mp he
      exact (mem_erase.mp hk).1 (hinj (mem_erase.mp hk).2 hj (hx.trans e))
  · intro hne; by_cases h : x ∈ s.image m
    · right; obtain ⟨k,hk,rfl⟩ := mem_image.mp h; exact mem_image.mpr ⟨k,mem_erase.mpr ⟨fun e => hne (congrArg m e),hk⟩,rfl⟩
    · exact Or.inl h
end SRSegre
