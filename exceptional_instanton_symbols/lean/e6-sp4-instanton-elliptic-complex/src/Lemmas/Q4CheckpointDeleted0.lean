import Lemmas.Q4CheckpointZeroCounts
namespace E6Sp4InstantonComplex.Q4Checkpoint
open Q4Replay ThreeEC
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000
set_option Elab.async false
theorem packed_index_count (v : Array ℕ) : (List.range v.size).countP (fun n => (v.getD n 0 != 0)) = v.toList.countP (· != 0) := by
  have hw : (List.range v.size).map (fun n => v.getD n 0) = v.toList := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      have hm : i < v.size := by simpa using hj
      simp [hm]
  rw [← hw,List.countP_map]; rfl
theorem deleted_from_packed (b : Fin 64) (n : ℕ) (d : Payload) (hlen : (bucket b).length = n) (hsize : d.1.size = n)
    (hrank : d.1.toList.countP (· != 0) = deletedRanks b)
    (h : ∀ i < n, checkAt d 1024 (fastRow true) (bucket b) i = true) : deletedOK b := by
  have hw := rank_from_packed 1024 (fastRow true) d (bucket b) (fun i => h i (hlen ▸ i.isLt))
  simp only [hlen,packed_hasAct,← hsize,packed_index_count,hrank] at hw; exact hw
/-- Small static witnesses for even residues 0,2,4,6; residue 0 shares the pilot data. -/
def groupData : Fin 4 → Payload
  | 0 => deletedPayload0
  | 1 => eval% payload 1024 ((bucket 2).map (fastRow true))
  | 2 => eval% payload 1024 ((bucket 4).map (fastRow true))
  | _ => eval% payload 1024 ((bucket 6).map (fastRow true))
def groupN : Fin 4 → ℕ | 0 => 1208 | 1 => 922 | 2 => 837 | _ => 912
def groupB (i : Fin 4) : Fin 64 := ⟨0+2*i.val,by omega⟩
def groupCheck (i : Fin 4) := checkAt (groupData i) 1024 (fastRow true) (bucket (groupB i))
private theorem lens : ∀ i : Fin 4, (bucket (groupB i)).length = groupN i := by decide +kernel
private theorem sizes : ∀ i : Fin 4, (groupData i).1.size = groupN i := by decide +kernel
private theorem counts : ∀ i : Fin 4, (groupData i).1.toList.countP (· != 0) = deletedRanks (groupB i) := by decide +kernel
attribute [local irreducible] deletedOK bucket deletedRanks groupN groupData fastRow packedAct
/-- Only independent row checks remain: ranks, sizes, enumeration, and the checker equivalence are already certified. -/
theorem deletedEvenG0_from_checks (i : Fin 4) (h : ∀ j < groupN i, groupCheck i j = true) : deletedOK ⟨0+2*i.val,by omega⟩ := by
  exact deleted_from_packed (groupB i) (groupN i) (groupData i) (lens i) (sizes i) (counts i) h
end E6Sp4InstantonComplex.Q4Checkpoint
