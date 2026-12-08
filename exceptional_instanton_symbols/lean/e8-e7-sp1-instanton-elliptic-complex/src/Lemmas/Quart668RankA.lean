import Lemmas.Quart668BatchA
import Lemmas.Quart668BatchA2fresh
import Lemmas.Quart668BatchA3small
import Lemmas.Quart668BatchA4
import Lemmas.Quart668LowerBoth
namespace E8E7Sp1InstantonComplex.Replay.QuartNum.Cert668A
open Sparse Dep Chunks Radix
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
private lemma join {L : List Sparse.Row} {m} (h : (L.take m).all T = true) (t : (L.drop m).all T = true) : L.all T = true := by rw [←List.take_append_drop m L,List.all_append,h,t]; rfl
lemma nulls : C.all T = true := by
  apply join p0; apply join p1; simp only [List.drop_drop]; apply join p2; simp only [List.drop_drop]; apply join p3; simp only [List.drop_drop]; apply join p4; simp only [List.drop_drop]; apply join p5; simp only [List.drop_drop]; apply join p6; simp only [List.drop_drop]; apply join p7; exact p8
lemma sz : RR.length ≤ 668 := by decide +kernel
theorem fullRank : Module.finrank ℂ (space (quartBlock false 13690693036362)) = 621 := by
  apply Nat.le_antisymm _ Large.lower668.1
  change Module.finrank ℂ (space (quartBlock false w)) ≤ 621
  rw [blockEq,MP.same,src,mat,← n]
  exact Radix.upper (by decide) restore numcodes nummass sz nulls
end E8E7Sp1InstantonComplex.Replay.QuartNum.Cert668A
