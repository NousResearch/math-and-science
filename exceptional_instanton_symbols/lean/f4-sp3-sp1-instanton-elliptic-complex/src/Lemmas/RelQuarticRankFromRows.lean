import Lemmas.RelQuarticReverse
import Lemmas.RelQuarticOwners
import Lemmas.SplitFourFullRun
namespace F4Sp3Sp1InstantonComplex.RelQ
open C3Sparse ZRows
open private diag tri tp from Lemmas.RelQuarticAssembly
private lemma owner_wit (j : J) (h : ownerOK j) : ∃ (i : Fin 9072) (l : ZL) (c : ℤ), fRow i = l ++ [(j.val,c)] ∧ c ≠ 0 ∧ ∀ p ∈ l, p.1 < j.val := by
  obtain ⟨⟨hb,he⟩,hl⟩ := (show (_ ∧ _) ∧ _ from by simpa only [ownerOK,Bool.and_eq_true,decide_eq_true_eq] using h)
  cases eqn : (fRow (owner j)).getLast? with
  | none => simp [eqn] at he
  | some p => obtain ⟨k,c⟩ := p; simp [eqn] at he; obtain ⟨rfl,hc⟩ := he
              obtain ⟨l,e⟩ := List.getLast?_eq_some_iff.mp eqn
              refine ⟨⟨_,hb⟩,l,c,e,hc,?_⟩
              simpa [e,List.dropLast_concat,List.all_eq_true] using hl
theorem cert_from_rows_and_owners (h : ∀ i : Fin 9072, rowTest i) (w : OwnerSpan 0 8036) : Certificate zFour 8036 := by
  have rev := reverse_of_witnesses h (fun j => owner_wit j (w _ (Nat.zero_le _) j.isLt))
  have heq := le_antisymm (cover_of_rows h) rev
  have dim : Module.finrank ℂ C4a = 8036 := by
    rw [heq]; exact (finrank_span_eq_card (zPivotLI vk tp diag tri)).trans (Fintype.card_fin 8036)
  have H := FourElim.full_run_certificate
  have hr := sparse_echelon_sound H
  have hs : C4a = spanC zFour := z_rows_spec.2
  rw [← hs,dim] at hr; rw [hr]; exact H
end F4Sp3Sp1InstantonComplex.RelQ
