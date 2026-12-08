import Lemmas.Q4CheckpointZeroData
namespace E6Sp4InstantonComplex.Q4Checkpoint
open Q4Replay ThreeEC
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000
set_option Elab.async false
theorem packed_hasAct (d : Payload) (i : ℕ) : (packedAct d i).isSome = (d.1.getD i 0 != 0) := by
  unfold packedAct
  by_cases h : d.1.getD i 0 = 0
  · rw [show (512 : Nat) = 511+1 by decide, unpack, ite_eq_left h, h]; rfl
  · rw [show (512 : Nat) = 511+1 by decide, unpack, ite_eq_right h]; simp; simpa using h
private theorem index_count (v : Array ℕ) : (List.range v.size).countP (fun n => (v.getD n 0 != 0)) = v.toList.countP (· != 0) := by
  have hw : (List.range v.size).map (fun n => v.getD n 0) = v.toList := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      have hm : i < v.size := by simpa using hj
      simp [hm]
  rw [← hw,List.countP_map]; rfl
private theorem hlen : (bucket 0).length = 1208 := by decide +kernel
private theorem hsize : deletedPayload0.1.size = 1208 := by decide +kernel
private theorem packedCount : deletedPayload0.1.toList.countP (· != 0) = deletedRanks 0 := by decide +kernel
attribute [local irreducible] deletedOK rank? bucket deletedCheck0 fastRow deletedPayload0 packedAct deletedRanks
/-- With the static pivot count and source length certified, only individual row checks remain. -/
theorem deleted0_from_checks (h : ∀ i < 1208, deletedCheck0 i = true) : deletedOK 0 := by
  have hw := rank_from_packed 1024 (fastRow true) deletedPayload0 (bucket 0) (fun i => by have hi := h i (hlen ▸ i.isLt); unfold deletedCheck0 at hi; exact hi)
  simp only [hlen,packed_hasAct,← hsize,index_count,packedCount] at hw; unfold deletedOK; exact hw
end E6Sp4InstantonComplex.Q4Checkpoint
