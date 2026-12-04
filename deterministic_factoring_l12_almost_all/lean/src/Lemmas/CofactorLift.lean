import Mathlib
namespace V7
theorem cofactorLift {X p M : ℕ} [NeZero M] (S : Finset ℕ) (T : Finset (ZMod M)ˣ) (hs : ∀ n ∈ S, p∣n ∧ n≤X ∧ ∃ u ∈ T,(u : ZMod M) = (n/p:ℕ)) : S.card ≤ T.card*(X/(p*M)+1) := by
  classical
  let R := T.image fun u : (ZMod M)ˣ => (u:ZMod M).val
  let f (n : ℕ) := ((n/p)%M,(n/p)/M)
  let D := R.product (Finset.range (X/(p*M)+1))
  have hm : Set.MapsTo f (↑S) (↑D) := by
    intro n hn;obtain ⟨_,hnx,u,hu,he⟩ := hs n hn
    apply Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨u,hu,?_⟩,Finset.mem_range.mpr ?_⟩
    · rw [he,ZMod.val_natCast]
    · change n/p/M < _;rw [Nat.div_div_eq_div_mul];exact Nat.lt_succ_of_le (Nat.div_le_div_right hnx)
  have hi : Set.InjOn f ↑S := by
    intro n hn k hk he
    obtain ⟨hd,_,_⟩ := hs n hn;obtain ⟨he',_,_⟩ := hs k hk
    have h1 := congrArg Prod.fst he;have h2 := congrArg Prod.snd he
    change n/p%M=k/p%M at h1;change n/p/M=k/p/M at h2
    have heq : n/p=k/p := by rw [← Nat.mod_add_div (n/p) M,h1,h2,Nat.mod_add_div]
    rw [← Nat.mul_div_cancel' hd,heq,Nat.mul_div_cancel' he']
  have h := Finset.card_le_card_of_injOn f hm hi
  have hc : D.card = R.card*(X/(p*M)+1) := (Finset.card_product _ _).trans (by simp)
  exact h.trans (hc.le.trans (Nat.mul_le_mul_right _ Finset.card_image_le))
end V7
