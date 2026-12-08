import Lemmas.QuadChartMP
namespace E8E7Sp1InstantonComplex.Replay.QuartNum.Chunks
open Sparse
open private build_spec triLI from Lemmas.SparseReplay
abbrev Snap := List (Nat × Row)
def table (s : Snap) : Tab := Std.TreeMap.ofList s
abbrev Agrees (rs : List Row) (t : Tab) := ∀ S : Submodule ℂ (Nat → ℂ), Fits S t ↔ ∀ r ∈ rs, vec r ∈ S
lemma empty : Agrees [] ∅ := by intro S; simp only [List.not_mem_nil,false_implies,implies_true,iff_true]; intro k r h; simp at h
lemma advance {p : List Row} {t : Tab} (h : Agrees p t) (b : List Row) (f : Nat) (u : Snap) (hc : (build f t b).map Std.TreeMap.toList = some (table u).toList) : Agrees (p ++ b) (table u) := by
  obtain ⟨v,hv,he⟩ := Option.map_eq_some_iff.mp hc
  have eqv := Std.TreeMap.equiv_iff_toList_eq.mpr he
  intro S
  have hh : Fits S (table u) ↔ Fits S v := by unfold Fits; simp only [eqv.getElem?_eq]
  rw [hh,build_spec S f b _ _ hv,h S]; simp only [List.mem_append]; grind
lemma finish {rs : List Row} {t : Tab} (h : Agrees rs t) (hg : good t = true) : Module.finrank ℂ (space rs) = t.size := by
  let p : Fin t.keys.length → ℕ := t.keys.get
  let v (i : Fin t.keys.length) := val t[p i]!
  have ht : t.keys.Pairwise (· < ·) := (Std.TreeMap.ordered_keys (t:=t)).imp fun e => Nat.compare_eq_lt.mp e
  have H (i : Fin t.keys.length) := Bool.and_eq_true_iff.mp (List.all_eq_true.mp hg (p i) (t.keys.get_mem i))
  have li := triLI v p (fun i => of_decide_eq_true (H i).1) (by
    intro i j hij; apply List.sum_eq_zero; intro z hz; obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hz; have hl : p j ≤ q.1 := of_decide_eq_true (List.all_eq_true.mp (H j).2 _ hq)
    have hl' : p i < p j := List.pairwise_iff_get.mp ht i j hij
    simp [show q.1 ≠ p i by omega])
  let S := Submodule.span ℂ (Set.range (fun i => vec t[p i]!))
  have hfit : Fits S t := by
    intro k r hr; have hm := (Std.TreeMap.getElem?_eq_some_iff.mp hr).choose
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp (Std.TreeMap.mem_keys.mpr hm); change p i=k at hi
    apply Submodule.subset_span; refine ⟨i,?_⟩; change vec t[p i]! = vec r; rw [hi]; exact congrArg vec (Option.some.inj ((Std.TreeMap.getElem?_eq_some_getElem! hm).symm.trans hr))
  have hle : space rs ≤ S := Submodule.span_le.mpr (by rintro _ ⟨r,hr,rfl⟩; exact (h S).mp hfit r hr)
  have hfit' : Fits (space rs) t := (h _).mpr (fun r hr => Submodule.subset_span ⟨r,hr,rfl⟩)
  have hge : S ≤ space rs := Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact hfit' (p i) _ (Std.TreeMap.getElem?_eq_some_getElem! (Std.TreeMap.mem_keys.mp (t.keys.get_mem i))))
  rw [le_antisymm hle hge]; exact (finrank_span_eq_card li).trans (Fintype.card_fin _ |>.trans Std.TreeMap.length_keys)
end E8E7Sp1InstantonComplex.Replay.QuartNum.Chunks
