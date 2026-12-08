import Lemmas.QuartTernaryStrict
namespace E8E7Sp1InstantonComplex.Replay.QuartNum.ZeroDeleted
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
def band (start count : Nat) := (List.range count).all (fun i => S (start+i))
lemma bandH {a b i : Nat} (h : band a b = true) (h1 : a ≤ i) (h2 : i < a+b) : S i = true := by
  have hh := List.all_eq_true.mp h (i-a) (List.mem_range.mpr (by omega)); simpa only [show a+(i-a)=i by omega] using hh
set_option trace.profiler true in
set_option trace.profiler.threshold 1 in
theorem first : band 0 128 = true := by decide +kernel
end E8E7Sp1InstantonComplex.Replay.QuartNum.ZeroDeleted
