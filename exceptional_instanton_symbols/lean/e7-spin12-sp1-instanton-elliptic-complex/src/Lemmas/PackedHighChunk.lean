import Lemmas.PackedHighRank
namespace E7Spin12Sp1InstantonComplex.PackedFour
open RankCert
open private hEnd from Lemmas.PackedHighRank
abbrev Snap := List (ℕ × Row)
def tableOf (t : Snap) : Tab := Std.TreeMap.ofList t
def advance (f : ℕ) (t : Snap) (rs : List Row) : Option Snap := (hBuild f (tableOf t) rs).map Std.TreeMap.toList
def acc (rs : List Row) (t : Tab) := ∀ S, Fits S t ↔ ∀ r ∈ rs, vec r ∈ S
private theorem fits_equiv (t u : Tab) (he : t.toList=u.toList) (S) : Fits S t ↔ Fits S u := by
  have h := Std.TreeMap.equiv_iff_toList_eq.mpr he
  unfold Fits; simp only [h.getElem?_eq]
theorem acc_nil : acc [] (tableOf []) := by intro S; simp only [List.not_mem_nil,false_implies,implies_true,iff_true]; intro k r hr; change (∅ : Tab)[k]? = some r at hr; simp at hr
theorem acc_step {f : ℕ} {a b : Snap} {rs chunk : List Row} (ha : acc rs (tableOf a)) (h : advance f a chunk = some b) (he : (tableOf b).toList = b) : acc (rs ++ chunk) (tableOf b) := by
  obtain ⟨t,hb,ht⟩ := Option.map_eq_some_iff.mp h
  intro S; rw [←fits_equiv t (tableOf b) (ht.trans he.symm),hBuild_spec S f chunk _ _ hb,ha S,List.forall_mem_append]
theorem high_chunk_rank (rs : List Row) (b : Snap) (n : ℕ) (ha : acc rs (tableOf b)) (hg : good (tableOf b) ∧ (tableOf b).size=n) : hDim rs = n := (hEnd rs _ ha hg.1).trans hg.2
end E7Spin12Sp1InstantonComplex.PackedFour
