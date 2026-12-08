import Lemmas.QuadChartMP
namespace E8E7Sp1InstantonComplex.Replay.QuartNum.MP
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
def smallfull : List (Nat × Nat) := [(9013339568590,1),(9079976505872,1),(11074923870674,1),(11141426725392,1),(11141560807956,1),(11208063662674,1),(13269786376658,1),(13336289231376,1),(13273947126226,2),(13340449980944,2),(13340584063508,2),(13407086918226,2),(9084271473040,6),(9150774327758,6),(11075058088398,6),(11141560812048,6),(11145855775124,6),(11208067856850,6),(11278861484560,6),(13344879030676,12),(13477884740112,12),(13274081343950,13),(13340584067600,13),(13407091112402,13)]
def test (d : Bool) (x : Nat × Nat) := Sparse.rank? 160 (rows d x.1) == some x.2
private theorem r0 : (smallfull.take 12).all (test false) = true := by decide +kernel
private theorem r1 : (smallfull.drop 12).all (test false) = true := by decide +kernel
theorem of_all {d : Bool} {l : List (Nat × Nat)} (h : l.all (test d) = true) {w n : Nat} (hm : (w,n) ∈ l) : Module.finrank ℂ (Sparse.space (quartBlock d w)) = n := rank_of (beq_iff_eq.mp (List.all_eq_true.mp h _ hm))
theorem full24 {w n : Nat} (hm : (w,n) ∈ smallfull) : Module.finrank ℂ (Sparse.space (quartBlock false w)) = n := by
  have he := List.take_append_drop 12 smallfull
  rw [←he,List.mem_append] at hm
  exact hm.elim (of_all r0) (of_all r1)
end E8E7Sp1InstantonComplex.Replay.QuartNum.MP
