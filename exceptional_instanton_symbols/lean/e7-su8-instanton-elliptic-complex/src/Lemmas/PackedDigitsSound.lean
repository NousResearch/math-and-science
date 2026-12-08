import Lemmas.PackedDigitsInsert
open private triLI from Lemmas.LowRankCert
namespace E7Su8InstantonComplex.LowRankCert.Packed
lemma run_spec {t u : T} (v : ℕ → Row) (hv : Reps t v) (xs : List (Row × Plan)) (hr : run t (xs.map (fun p => (tag p.1,p.2))) = some u) : ∃ v', Reps u v' ∧ ∀ S, FitsP S u v' ↔ FitsP S t v ∧ ∀ p ∈ xs, vec p.1 ∈ S := by
  induction xs generalizing t v with
  | nil => cases hr; exact ⟨v,hv,fun S => by simp⟩
  | cons p xs ih =>
    obtain ⟨r,c⟩ := p; simp only [List.map_cons, run] at hr
    cases hh : redp t c.ops (tag r) with
    | none => simp [hh] at hr
    | some d =>
      obtain ⟨s,hs,hh'⟩ := redp_spec v hv c.ops r hh
      cases hi : insertP t c.pivot d with
      | none => simp [hh,hi] at hr
      | some t' =>
        obtain ⟨v',hv',h'⟩ := insert_spec v hv c.pivot s (hs ▸ hi)
        obtain ⟨v'',hv'',h''⟩ := ih v' hv' (by simpa [hh,hi] using hr)
        refine ⟨v'',hv'',?_⟩; intro S; rw [h'',h']; simp only [List.mem_cons,forall_eq_or_imp]; constructor
        · rintro ⟨⟨hf,hs⟩,ht⟩; exact ⟨hf,(hh' S hf).mp hs,ht⟩
        · rintro ⟨hf,hr,ht⟩; exact ⟨⟨hf,(hh' S hf).mpr hr⟩,ht⟩
theorem packed_rank (xs : List (Row × Plan)) {u : T} (hr : run ∅ (xs.map (fun p => (tag p.1,p.2))) = some u) : Module.finrank ℂ (space (xs.map Prod.fst)) = u.size := by
  let z : ℕ → Row := fun _ => []
  obtain ⟨v,hv,hs⟩ := run_spec z (by intro k d hd; simp at hd) xs hr
  let p : Fin u.keys.length → ℕ := u.keys.get
  have hu : u.keys.Pairwise (· < ·) := (Std.TreeMap.ordered_keys (t:=u)).imp fun e => Nat.compare_eq_lt.mp e
  have hm (i : Fin u.keys.length) : p i ∈ u := Std.TreeMap.mem_keys.mp (u.keys.get_mem i)
  have hp (i : Fin u.keys.length) := (hv _ _ (Std.TreeMap.getElem?_eq_some_getElem! (hm i))).2
  have li := triLI (fun i => val (v (p i))) p (fun i => diag_nonzero (hp i).1 _ (hp i).2.1 (hp i).2.2) (fun i j hij => low_zero (hp j).1 _ (hp j).2.1 _ (List.pairwise_iff_get.mp hu i j hij))
  let S := Submodule.span ℂ (Set.range fun i => vec (v (p i)))
  have emp (R : Submodule ℂ (ℕ → ℂ)) : FitsP R ∅ z := by intro k d hd; simp at hd
  have hfit : FitsP S u v := by
    intro k d hd; obtain ⟨i,hi⟩ := List.mem_iff_get.mp (Std.TreeMap.mem_keys.mpr (Std.TreeMap.getElem?_eq_some_iff.mp hd).choose); exact Submodule.subset_span ⟨i,by change vec (v (p i)) = _; rw [show p i=k from hi]⟩
  have hle : space (xs.map Prod.fst) ≤ S := Submodule.span_le.mpr (by rintro _ ⟨r,hr,rfl⟩; obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr; exact ((hs S).mp hfit).2 q hq)
  have hf := (hs (space (xs.map Prod.fst))).mpr ⟨emp _,fun q hq => Submodule.subset_span ⟨q.1,List.mem_map_of_mem hq,rfl⟩⟩
  have hge : S ≤ space (xs.map Prod.fst) := Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact hf (p i) _ (Std.TreeMap.getElem?_eq_some_getElem! (hm i)))
  rw [le_antisymm hle hge]; exact (finrank_span_eq_card li).trans ((Fintype.card_fin _).trans Std.TreeMap.length_keys)
end E7Su8InstantonComplex.LowRankCert.Packed
