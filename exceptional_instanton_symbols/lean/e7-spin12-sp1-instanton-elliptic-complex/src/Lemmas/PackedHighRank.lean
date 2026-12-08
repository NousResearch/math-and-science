import Lemmas.PackedHighMerge
namespace E7Spin12Sp1InstantonComplex.PackedFour
open RankCert
open private triLI from Lemmas.SparseElimination
open private entry fast_eq from Lemmas.PackedRank
set_option maxHeartbeats 1500000
noncomputable def hDim (rs : List Row) := Module.finrank ℂ (space rs)
private lemma hEnd (rs : List Row) (t : Tab) (H : ∀ S, Fits S t ↔ ∀ r ∈ rs, vec r ∈ S) (hg : good t) : hDim rs = t.size := by
  let p : Fin t.keys.length → ℕ := t.keys.get
  let v (i : Fin t.keys.length) := val t[p i]!
  have ht : t.keys.Pairwise (· < ·) := (Std.TreeMap.ordered_keys (t:=t)).imp fun e => Nat.compare_eq_lt.mp e
  have E (i : Fin t.keys.length) := Bool.and_eq_true_iff.mp (List.all_eq_true.mp hg (p i) (t.keys.get_mem i))
  have li := triLI v p (fun i => of_decide_eq_true (E i).1) (by
    intro i j hij; apply List.sum_eq_zero; intro z hz; obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hz
    have hl : p j ≤ q.1 := of_decide_eq_true (List.all_eq_true.mp (E j).2 _ hq)
    have hl' : p i < p j := List.pairwise_iff_get.mp ht i j hij
    simp [show q.1 ≠ p i by omega])
  let S := Submodule.span ℂ (Set.range (fun i => vec t[p i]!))
  have hfit : Fits S t := by
    intro k r hr; have hm := (Std.TreeMap.getElem?_eq_some_iff.mp hr).choose
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp (Std.TreeMap.mem_keys.mpr hm); change p i=k at hi
    apply Submodule.subset_span; refine ⟨i,?_⟩; change vec t[p i]! = vec r; rw [hi]; exact congrArg vec (Option.some.inj ((Std.TreeMap.getElem?_eq_some_getElem! hm).symm.trans hr))
  have hle : space rs ≤ S := Submodule.span_le.mpr (by rintro _ ⟨r,hr,rfl⟩; exact (H S).mp hfit r hr)
  have hfit' : Fits (space rs) t := (H _).mpr (fun r hr => Submodule.subset_span ⟨r,hr,rfl⟩)
  have hge : S ≤ space rs := Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact hfit' (p i) _ (Std.TreeMap.getElem?_eq_some_getElem! (Std.TreeMap.mem_keys.mp (t.keys.get_mem i))))
  unfold hDim; rw [le_antisymm hle hge]; exact (finrank_span_eq_card li).trans (Fintype.card_fin _ |>.trans Std.TreeMap.length_keys)
def hRank (f : ℕ) (rs : List Row) := (hBuild f ∅ rs).bind (fun t => if good t then some t.size else none)
theorem hRank_sound (f : ℕ) (rs : List Row) (n : ℕ) (h : hRank f rs = some n) : hDim rs = n := by
  unfold hRank at h; cases hb : hBuild f ∅ rs with
  | none => simp [hb] at h
  | some t =>
    rw [hb] at h; dsimp only [Option.bind] at h; split at h <;> rename_i hg
    · cases h; apply hEnd _ _ _ hg; intro S; rw [hBuild_spec S f rs ∅ t hb, and_iff_right]; intro k r hr; simp at hr
    · contradiction
theorem high_block_rank (d : Bool) (w : Weight) {rs : List Row} {f n : ℕ} (heq : batch d w = rs) (h : hRank f rs = some n) : Module.finrank ℂ (qBlock d w) = n := by
  let xs := qcSources w
  let r (i : {x // x ∈ xs}) := row d i.val
  have he : qcZCol d '' {x | x ∈ qcSources w} = Set.range (fun i a => (CubicCert.val (r i) a : ℂ)) := by
    ext v; constructor
    · rintro ⟨x,hx,rfl⟩; exact ⟨⟨x,hx⟩,(entry d x).symm⟩
    · rintro ⟨i,rfl⟩; exact ⟨i.val,i.property,entry d _⟩
  rw [qc_span,he,CubicCert.compressed r xs.attach (by simp)]
  have e : xs.attach.map (fun i => CubicCert.encode (r i)) = batch d w := by simp [batch,r,xs,←fast_eq]
  rw [e,heq]; exact hRank_sound f rs n h
end E7Spin12Sp1InstantonComplex.PackedFour
