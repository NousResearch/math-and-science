import Lemmas.CubicLiteralData
namespace E6InstantonComplex.RCSparse
set_option maxHeartbeats 60000000
set_option maxRecDepth 8000
def rcW (u : Nat) : Row RCColumn := (wtN u).map fun (i,z) => (decodeCol i,z)
def testU (u : Nat) : Bool := decide (rawN u = triple litPair (selN u)) && unitCheck (decodeCol u) (bindRow (rcW u) (fun k => rawN (encodeCol k)))
def batchProp (s : Nat) := ∀ g : Fin 13, ∀ i : Fin 54, testU ((13*s+g.val)*54+i.val) = true
private theorem tripleEq (t : IncTuple 3) : triple litPair t = triple pairRow t := by
  unfold triple
  rw [literalPairExact _ _ (t.2 (by decide : (1:Fin 3)<2)), literalPairExact _ _ (t.2 (by decide : (0:Fin 3)<2)), literalPairExact _ _ (t.2 (by decide : (0:Fin 3)<1))]
theorem literalFromBatches (hc : ∀ s : Fin 6, batchProp s.val) : ∃ (s : RCColumn → IncTuple 3) (w : RCColumn → Row RCColumn), ∀ i, unitCheck i (bindRow (w i) (fun k => triple pairRow (s k))) = true := by
  have tests (j : RCColumn) : testU (encodeCol j) = true := by
    obtain ⟨l,i⟩ := j
    have hl : encodeGen l < 78 := by cases l with | inl a => exact Nat.lt_trans a.isLt (by decide) | inr b => have := b.isLt; change 52+b.val<78; omega
    have h := hc ⟨encodeGen l/13,by omega⟩ ⟨encodeGen l%13,Nat.mod_lt _ (by decide)⟩ i
    simpa only [Fin.val_mk,Nat.div_add_mod,encodeCol] using h
  have H (j : RCColumn) := Bool.and_eq_true_iff.mp (tests j)
  have rows (j : RCColumn) : rawN (encodeCol j) = triple pairRow (selN (encodeCol j)) := (of_decide_eq_true (H j).1).trans (tripleEq _)
  refine ⟨fun j => selN (encodeCol j),fun j => rcW (encodeCol j),fun i => ?_⟩
  simpa only [rows,decodeCol_encodeCol] using (H i).2
end E6InstantonComplex.RCSparse
