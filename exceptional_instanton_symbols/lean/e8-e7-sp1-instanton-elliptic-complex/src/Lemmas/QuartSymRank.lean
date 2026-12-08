import Lemmas.QuartSymIdeal
import Lemmas.QuartSymCoeff
import Lemmas.QuartSymWeight
namespace E8E7Sp1InstantonComplex.QuartSym
noncomputable section
abbrev U := Fin 112
def alive (d : Bool) (m : U) (t : IncTuple 4) := d = false ∨ ∀ j, t.val j ≠ m
def selected (d : Bool) (m : U) (n : ℕ) (t : IncTuple 4) : Prop := alive d m t ∧ (∑ l, Replay.wt (t.val l).val) = n
def sectorRank (d : Bool) (m : U) (n : ℕ) := Module.finrank ℂ ((splitIdeal false 4).map (rowFilter (selected d m n)))
private lemma profile_sorted (q : Fin 9) (t : IncTuple 4) : profile (moved q t).val = moveW q (profile t.val) := by
  rw [←profile_move]; funext j; apply Fin.ext
  exact Equiv.sum_comp (Tuple.sort (axMove q ∘ t.val)) (fun l => digit (axMove q (t.val l)) j)
private lemma alive_sorted (d : Bool) (q : Fin 9) (m : U) (t : IncTuple 4) : alive d (axMove q m) (moved q t) ↔ alive d m t := by
  unfold alive; apply or_congr_right
  let σ := Tuple.sort (axMove q ∘ t.val)
  change (∀ l, axMove q (t.val (σ l)) ≠ axMove q m) ↔ _
  simp only [ne_eq,(axMoveInv q).injective.eq_iff]; constructor
  · intro h j; obtain ⟨l,rfl⟩ := σ.surjective j; exact h l
  · exact fun h l => h (σ l)
private lemma chosen (d : Bool) (m : U) (q : Fin 9) (v : Profile) (t : IncTuple 4) : selected d (axMove q m) (encodeW (moveW q v)) (moved q t) ↔ selected d m (encodeW v) t := by
  simp only [selected,alive_sorted,← pack_profile,encodeW_inj.eq_iff,profile_sorted,(show Function.Injective (moveW q) from (fun a b h => by simpa only [moveW_inv] using congrArg (moveW q) h)).eq_iff]
theorem sector_generator (d : Bool) (m : U) (q : Fin 9) (v : Profile) : sectorRank d (axMove q m) (encodeW (moveW q v)) = sectorRank d m (encodeW v) := by
  unfold sectorRank
  rw [← (AxisPull (axLin q) 4).finrank_map_eq ((splitIdeal false 4).map _),←Submodule.map_comp,filter_move q _ _ (chosen d m q v),Submodule.map_comp,ideal_move]
def wordW (qs : List (Fin 9)) (v : Profile) := qs.foldr moveW v
def wordAxis (qs : List (Fin 9)) (m : U) := qs.foldr axMove m
theorem sector_word (d : Bool) (qs : List (Fin 9)) (m : U) (v : Profile) : sectorRank d (wordAxis qs m) (encodeW (wordW qs v)) = sectorRank d m (encodeW v) := by
  induction qs with
  | nil => rfl
  | cons q qs ih => exact (sector_generator d (wordAxis qs m) q (wordW qs v)).trans ih
private lemma full_irrel (m : U) (n : ℕ) : sectorRank false m n = sectorRank false 0 n := by
  have h : selected false m n = selected false 0 n := by funext t; simp [selected,alive]
  unfold sectorRank; rw [h]
theorem sector_orbit (d : Bool) (qs : List (Fin 9)) (v : Profile) (h : d = false ∨ wordAxis qs 0 = 0) : sectorRank d 0 (encodeW (wordW qs v)) = sectorRank d 0 (encodeW v) := by
  rcases h with rfl|h
  · rw [←full_irrel (wordAxis qs 0)]; exact sector_word false qs 0 v
  · simpa only [h] using sector_word d qs 0 v
end
end E8E7Sp1InstantonComplex.QuartSym
