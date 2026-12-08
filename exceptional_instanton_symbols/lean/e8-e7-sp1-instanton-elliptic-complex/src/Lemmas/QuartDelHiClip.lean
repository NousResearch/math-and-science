import Lemmas.QuartDel32Values
import Lemmas.QuartDelHiData
namespace E8E7Sp1InstantonComplex.QuartSym
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
noncomputable section
lemma clipped_le (n : Nat) : blockRank true n ≤ blockRank false n := by
  rw [←sector_eq_block,←sector_eq_block,sectorRank,sectorRank]
  have he : rowFilter (selected true 0 n) = (rowFilter (alive true 0)).comp (rowFilter (selected false 0 n)) := by
    classical
    apply LinearMap.ext; intro x; funext t
    change (if selected true 0 n t then x t else 0) = (if alive true 0 t then (if selected false 0 n t then x t else 0) else 0)
    by_cases h : alive true 0 t <;> simp [selected,h,show alive false 0 t from Or.inl rfl]
  rw [he,Submodule.map_comp]
  exact Submodule.finrank_map_le _ _
end
end E8E7Sp1InstantonComplex.QuartSym
namespace E8E7Sp1InstantonComplex.Replay.QuartNum.LowDel
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
set_option Elab.async false
lemma byClip {w a n p ids q} (hr : valid false (a,n)) (he : QuartSym.canonFast false w = QuartSym.canonFast false a) (hc : (List.range n).all (Large.test true w ids q n p) = true) : valid true (w,n) := by
  apply le_antisymm _ (Large.conclude (ids:=ids) (q:=q) (p:=p) (fun i => List.all_eq_true.mp hc _ (List.mem_range.mpr i.isLt)))
  apply (QuartSym.clipped_le w).trans
  have hw := QuartSym.canon_rank false w
  have ha := QuartSym.canon_rank false a
  rw [←QuartSym.fast_eq] at hw ha
  exact ((hw.symm.trans (congrArg (QuartSym.blockRank false) he)).trans ha).le.trans hr.le
macro "clip195" w:num : tactic => `(tactic| exact byClip (w:=$w) (a:=13411386079694) (n:=195) (p:=509) (ids:=eval% Large.selected true $w 509) (q:=eval% Large.matrix true $w 509 195) Q195.fullRank (by decide +kernel) (by decide +kernel))
theorem clipA : valid true (13411386079694,195) := by clip195 13411386079694
end E8E7Sp1InstantonComplex.Replay.QuartNum.LowDel
