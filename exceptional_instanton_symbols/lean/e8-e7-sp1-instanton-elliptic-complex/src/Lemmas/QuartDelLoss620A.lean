import Lemmas.QuartDelLossUniversal
import Lemmas.Quart668RankA
namespace E8E7Sp1InstantonComplex.Replay.QuartNum.LowDel
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
set_option Elab.async false
def strip (lo len : Nat) (T : Nat → Bool) := (List.range len).all fun j => T (lo+j)
lemma stripH {lo len i : Nat} {T : Nat → Bool} (h : strip lo len T = true) (h1 : lo ≤ i) (h2 : i < lo+len) : T i = true := by
  have hm : i-lo ∈ List.range len := List.mem_range.mpr (by omega)
  simpa only [show lo+(i-lo)=i by omega] using (List.all_eq_true.mp h (i-lo) hm)
lemma stripAll {n w p ids : Nat} {q : Array Nat} {N : Nat} (hN : n ≤ N*100) (h : ∀ j : Fin N, strip (100*j.val) (min 100 (n-100*j.val)) (Large.test true w ids q n p) = true) : n ≤ QuartSym.blockRank true w := by
  apply Large.conclude (ids:=ids) (q:=q) (p:=p); intro i
  have hq : i.val/100 < N := by omega
  apply stripH (h ⟨i.val/100,hq⟩) <;> dsimp <;> omega
private def ids : Nat := eval% Large.selected true 13548820838862 1021
private def q : Array Nat := eval% Large.matrix true 13548820838862 1021 620
private def T := Large.test true 13548820838862 ids q 620 1021
private theorem h0 : strip 0 100 T = true := by decide +kernel
private theorem h1 : strip 100 100 T = true := by decide +kernel
private theorem h2 : strip 200 100 T = true := by decide +kernel
private theorem h3 : strip 300 100 T = true := by decide +kernel
private theorem h4 : strip 400 100 T = true := by decide +kernel
private theorem h5 : strip 500 100 T = true := by decide +kernel
private theorem h6 : strip 600 20 T = true := by decide +kernel
attribute [local irreducible] strip
theorem high620a : valid true (13548820838862,620) := by
  upperGap 13548820838862 13690693036362 620 1 621 Cert668A.fullRank
  apply stripAll (ids:=ids) (q:=q) (p:=1021) (N:=7) (by decide); intro j; fin_cases j
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
end E8E7Sp1InstantonComplex.Replay.QuartNum.LowDel
