import Lemmas.HolePencilArithmetic
open Finset
open scoped Classical

theorem srHoleEvenLoad {F K : Type} [Field F] [Fintype F] (hq : 5 < Fintype.card F) (he : Even (Fintype.card F)) (a b : Fˣ → K) (r : Fˣ) (x y : Fˣ → F) (hx : ∀ i j, x i=x j ↔ a i=a j) (hy : ∀ i j, y i=y j ↔ b i=b j) (f : Fˣ → F) (hf : SRarc f) (inc : ∀ i u, f u=x i*(u:F)+y i ↔ r*u^2=i) : (Fintype.card F-2)^2 ≤ 2*SRload a b := by
  classical
  let _ : CharP F 2 := CharP.congr (ringChar F) (FiniteField.even_card_iff_char_two.mpr (Nat.even_iff.mp he))
  have inj : Function.Injective (fun u : Fˣ => r*u^2) := by
    intro u v h
    rcases Units.sq_eq_sq_iff_eq_or_eq_neg.mp (mul_left_cancel h) with h | h
    · exact h
    · apply Units.ext; rw [h,Units.val_neg,CharTwo.neg_eq]
  obtain ⟨s,c,ht⟩ := srEvenArc hq he f hf
  have split (i : Fˣ) : x i=s ∨ y i=c := by
    apply ht
    obtain ⟨u,hu⟩ := Finite.injective_iff_surjective.mp inj i
    exact ⟨u,(inc i u).2 hu, fun v hv => inj (((inc i v).1 hv).trans hu.symm)⟩
  let S := univ.filter (fun i => x i=s)
  have hs (i : Fˣ) : i∈S ↔ x i=s := by simp [S]
  have hc (i : Fˣ) (hi : i ∈ Sᶜ) : y i=c := (split i).resolve_left (fun h => (mem_compl.mp hi) ((hs i).mpr h))
  apply srHoleBalance he (s:=S.card) (t:=Sᶜ.card)
  · have H := S.card_compl_add_card
    have H' := Fintype.card_eq_card_units_add_one F
    omega
  · exact srHoleSplitCounts a b S (fun i hi j hj => Or.inl ((hx i j).mp (((hs i).mp hi).trans ((hs j).mp hj).symm))) (fun i hi j hj => Or.inr ((hy i j).mp ((hc i hi).trans (hc j hj).symm)))
