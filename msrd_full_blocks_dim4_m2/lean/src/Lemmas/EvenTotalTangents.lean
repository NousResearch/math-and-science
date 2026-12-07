import Lemmas.OddArcCompletion
open Finset

noncomputable def srEvenFiber {F : Type} [Field F] [Fintype F] [DecidableEq F] (f : Fˣ → F) (a c : F) := univ.filter (fun u : Fˣ => f u - a * (u : F) = c)

theorem srEvenFiberSmall {F : Type} [Field F] [Fintype F] [DecidableEq F] (f : Fˣ → F) (h : SRarc f) (a c : F) : (srEvenFiber f a c).card ≤ 2 := by
  by_contra! hh
  obtain ⟨i,hi,j,hj,k,hk,hij,hik,hjk⟩ := two_lt_card.mp hh
  have hi := (mem_filter.mp hi).2; have hj := (mem_filter.mp hj).2; have hk := (mem_filter.mp hk).2
  apply h i j k hij hjk hik
  linear_combination ((k:F)-(i:F)) * (hj-hi) - ((j:F)-(i:F)) * (hk-hi)

theorem srEvenTotalTangents {F : Type} [Field F] [Fintype F] [DecidableEq F] (f : Fˣ → F) (h : SRarc f) : (∑ a : F, ∑ c : F, if (Finset.univ.filter (fun u : Fˣ => f u - a * (u : F) = c)).card = 1 then 1 else (0 : ℕ)) = 2 * (Fintype.card F - 1) := by
  classical
  let g (a : F) (u : Fˣ) := f u - a * (u:F)
  let T (a c : F) : ℕ := if (srEvenFiber f a c).card = 1 then 1 else 0
  change (∑ a, ∑ c, T a c) = _
  have swap (a : F) : (∑ c, T a c) = ∑ u, T a (g a u) := by
    have hh := sum_fiberwise_eq_sum_filter' (univ : Finset Fˣ) (univ : Finset F) (g a) (T a)
    simp only [sum_const, mem_univ, filter_true, smul_eq_mul] at hh
    rw [← hh]; apply sum_congr rfl; intro c _
    change T a c = (srEvenFiber f a c).card * T a c
    by_cases hc : (srEvenFiber f a c).card = 1 <;> simp [T,hc]
  have point (u : Fˣ) : (∑ a, T a (g a u)) = 2 := by
    let m (v : Fˣ) := (f v-f u)/((v:F)-(u:F))
    let E := (univ : Finset Fˣ).erase u
    have hn (v : Fˣ) (hv : v ≠ u) : (v:F)-(u:F) ≠ 0 := sub_ne_zero.mpr (fun e => hv (Units.ext e))
    have he (v : Fˣ) (hv : v ≠ u) (a : F) : m v = a ↔ g a u = g a v := by
      dsimp [m,g]; rw [div_eq_iff (hn v hv)]; constructor <;> intro k <;> linear_combination -k
    have hinj : Set.InjOn m ↑E := by
      intro v hv w hw e
      have hvu := (mem_erase.mp hv).1; have hwu := (mem_erase.mp hw).1
      by_contra ne
      apply h u v w (Ne.symm hvu) ne (Ne.symm hwu)
      exact (div_eq_div_iff (hn v hvu) (hn w hwu)).mp e
    have uniq (a : F) : (srEvenFiber f a (g a u)).card = 1 ↔ a ∉ E.image m := by
      rw [card_eq_one_iff_existsUnique]; constructor
      · rintro ⟨v,hv,hV⟩ ha
        obtain ⟨w,hw,hm⟩ := mem_image.mp ha
        have hwu := (mem_erase.mp hw).1
        have hu : u ∈ srEvenFiber f a (g a u) := mem_filter.mpr ⟨mem_univ _,rfl⟩
        have hw' : w ∈ srEvenFiber f a (g a u) := mem_filter.mpr ⟨mem_univ _, ((he w hwu a).mp hm).symm⟩
        exact hwu ((hV w hw').trans (hV u hu).symm)
      · intro ha
        refine ⟨u, mem_filter.mpr ⟨mem_univ _,rfl⟩, ?_⟩
        intro v hv
        by_contra hvu
        exact ha (mem_image.mpr ⟨v,mem_erase.mpr ⟨hvu,mem_univ _⟩,(he v hvu a).mpr (mem_filter.mp hv).2.symm⟩)
    change (∑ a : F, if (srEvenFiber f a (g a u)).card = 1 then 1 else (0:ℕ)) = _
    simp_rw [uniq]; rw [sum_boole]
    have hc : (univ.filter fun a => a ∉ E.image m) = (E.image m)ᶜ := by ext a; simp
    simp only [hc, Nat.cast_id, card_compl, card_image_of_injOn hinj, E, card_erase_of_mem (mem_univ _), card_univ]
    have hu := Fintype.card_eq_card_units_add_one (α := F)
    have hp : 0 < Fintype.card Fˣ := Fintype.card_pos
    omega
  simp_rw [swap]; rw [sum_comm]; simp_rw [point]; simp [Fintype.card_units, Nat.mul_comm]
