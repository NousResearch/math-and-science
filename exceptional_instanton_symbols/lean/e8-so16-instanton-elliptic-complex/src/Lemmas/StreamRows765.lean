import Lemmas.StreamInput01
import Lemmas.StreamInput02
import Lemmas.StreamInput03
open Lean Elab Term Meta
namespace E8So16InstantonComplex.Stream
open Sparse QuarticSparse
set_option maxRecDepth 30000
set_option maxHeartbeats 9000000
def original := c00 ++ c01 ++ c02 ++ c03
lemma original_ok : fastInput false W = original := by
  have eg : List.finRange 120 = genRange 0 8 ++ genRange 8 40 ++ genRange 48 36 ++ genRange 84 36 := by decide +kernel
  unfold fastInput original; rw [eg]; simp only [List.flatMap_append,← part00,← part01,← part02,← part03,part]

def priority {n} (l : List (Row n)) := l.filter (fun r => decide (r.length ≤ 4)) ++ l.filter (fun r => !decide (r.length ≤ 4))
lemma priority_space {n} (l : List (Row n)) : space (priority l) = space l := by
  apply le_antisymm <;> apply space_le.mpr <;> intro x h
  · apply mem_space; simp only [priority,List.mem_append,List.mem_filter] at h; tauto
  · apply mem_space; simp only [priority,List.mem_append,List.mem_filter]; by_cases hx : x.length ≤ 4 <;> simp [hx,h]

def original816 (i : Fin 816) : Row Size := original[i.val]!
lemma count816 : original.length = 816 := by decide +kernel
lemma changeN {n} (l : List (Row n)) (m : ℕ) (h : l.length = m) : (mat l).rank = Module.finrank ℂ (space (priority (transposeRows (fun i : Fin m => l[i.val]!)))) := by
  subst m; have he : l.get = (fun i : Fin l.length => l[i.val]!) := by funext i; simp [List.get_eq_getElem]
  rw [priority_space,transpose_rank,he]
theorem literal765 : qRank false W = Module.finrank ℂ (space (priority (transposeRows original816))) := by
  rw [qRank,rank_input,← fast_eq,original_ok]; exact changeN _ _ count816
end E8So16InstantonComplex.Stream
