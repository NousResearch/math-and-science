import Lemmas.QuartSymRaw
import Lemmas.QuartSymRank
namespace E8E7Sp1InstantonComplex.QuartSym
open CubicDictionary QuarticDictionary
noncomputable section
abbrev col0 (p : Src) : CF 4 := cwedge 3 (axis p.1) (cwedge 2 (axis p.2.1) (splitForm (RankRows.gen false p.2.2)))
private lemma space0 : splitIdeal false 4 = Submodule.span ℂ (Set.range col0) := by rw [RankRows.succ_rows false _ (RankRows.succ_rows false _ (RankRows.base false))]
private lemma clipped (d : Bool) (n : ℕ) (p : Src) (t : IncTuple 4) : rowFilter (selected d 0 n) (col0 p) t = if (∑ l, Replay.wt (t.val l).val) = n then (val (raw4 false d p) t : ℂ) else 0 := by
  classical
  have h := congrFun (col4_spec false d p) t
  change (if notDeleted d t then col0 p t else 0) = _ at h
  rw [← h]; change (if selected d 0 n t then col0 p t else 0) = _
  by_cases hw : (∑ l, Replay.wt (t.val l).val) = n <;> by_cases hd : notDeleted d t <;> simp_all [selected,show alive d 0 t ↔ notDeleted d t from Iff.rfl]
def rawAt (d : Bool) (n : ℕ) (p : Src) : ZRow (IncTuple 4) := if tag4 p = n then raw4 false d p else []
private lemma clipped' (d : Bool) (n : ℕ) (p : Src) (t : IncTuple 4) : rowFilter (selected d 0 n) (col0 p) t = (val (rawAt d n p) t : ℂ) := by
  rw [clipped]; unfold rawAt
  by_cases hp : tag4 p = n <;> by_cases ht : (∑ l, Replay.wt (t.val l).val) = n
  · simp [ht,hp]
  · simp [ht,hp,val_out d p t (by rwa [hp])]
  · rw [ite_eq_left ht,ite_eq_right hp,val_out d p t (by rw [ht]; exact Ne.symm hp)]; simp [val]
  · simp [ht,hp,val]
theorem sector_packed (d : Bool) (n : ℕ) : sectorRank d 0 n = Module.finrank ℂ (Sparse.space ((sources4 false).map fun p => encode (rawAt d n p))) := by
  unfold sectorRank; rw [space0,Submodule.map_span,←Set.range_comp]; have h : (rowFilter (selected d 0 n)) ∘ col0 = (fun p t => (val (rawAt d n p) t : ℂ)) := by funext p t; exact clipped' d n p t
  rw [h]; exact compressed _ _ (sources4_cover _)
end
end E8E7Sp1InstantonComplex.QuartSym
