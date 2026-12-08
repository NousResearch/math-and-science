import Lemmas.Quart1036Minor
import Lemmas.Quart1036RankNullity
import Lemmas.Quart1036Dual
import Lemmas.Quart1036NullA
import Lemmas.Quart1036NullB
import Lemmas.Quart1036NullC
import Lemmas.Quart1036NullD
namespace E8E7Sp1InstantonComplex.Replay.QuartNum.Q1036
open Sparse
set_option maxRecDepth 8192
attribute [local irreducible] isNull RR S R
theorem fullRank : Module.finrank ℂ (space (quartBlock false 11420733682060)) = 973 := by
  apply le_antisymm _ lower
  have allv (j : Nat) (hj : j<64) : isNull j = true := by
    by_cases h : j<16
    · exact nullA ⟨j,h⟩
    by_cases h' : j<32
    · convert nullB ⟨j-16,by omega⟩ using 2; dsimp; omega
    by_cases h'' : j<48
    · convert nullC ⟨j-32,by omega⟩ using 2; dsimp; omega
    · convert nullD ⟨j-48,by omega⟩ using 2; dsimp; omega
  have hlen : RR.length = 1036 := mat ▸ rowlen
  have hb (r) (hr : r∈S) (p) (hp : p∈r) : p.1 < RR.length := by
    rw [hlen]; exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp boundS _ hr) _ hp)
  have hz (r) (hr : r∈S) : (Dep.acc RR r).isEmpty = true := by
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hr
    have hi : i.val < 64 := lenS ▸ i.isLt
    have h := allv i.val hi
    unfold isNull at h; rw [getElem!_pos S i.val i.isLt] at h; exact h
  have h := upperGiven RR S hb hz
  rw [rankRel,hlen] at h
  rw [blockEq,MP.same,src,mat]; omega
end E8E7Sp1InstantonComplex.Replay.QuartNum.Q1036
