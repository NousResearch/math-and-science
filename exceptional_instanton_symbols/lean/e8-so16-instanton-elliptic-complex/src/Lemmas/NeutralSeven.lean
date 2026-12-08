import Lemmas.NeutralOne
namespace E8So16InstantonComplex.Neutral
set_option maxHeartbeats 15000000
set_option maxRecDepth 30000
set_option Elab.async false
def bankB : Bank := neutralBank 127
def freeB : List ℕ := neutralFree 127
private theorem hpb : bankB.items.all (pivotOK 127 freeB bankB) := by decide +kernel
private theorem heb : (erased 127).all (fun k => red bankB 816 817 (getR k) == some []) := by decide +kernel
theorem cap_seven : qRank false W ≤ axisRank b W + 7 := by
  have h := loss_of_lifts 127 freeB bankB (List.all_eq_true.mp hpb) (fun k hk => beq_iff_eq.mp (List.all_eq_true.mp heb k hk))
  exact (by decide +kernel : (127 : Fin 128) = b) ▸ (show qRank false W ≤ axisRank 127 W + 7 from h)
end E8So16InstantonComplex.Neutral
