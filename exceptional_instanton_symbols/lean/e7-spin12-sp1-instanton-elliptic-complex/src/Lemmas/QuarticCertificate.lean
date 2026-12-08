import Lemmas.QuarticFullTable
import Lemmas.PackedDelB
import Lemmas.PackedDelNLight
import Lemmas.PackedDelNMedium
import Lemmas.PackedDelNHeavy
import Lemmas.PackedCentralDeleted

namespace E7Spin12Sp1InstantonComplex
open PackedFour
attribute [local irreducible] qBlock repWt
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

/-- Deleted blocks with individual, rather than table-indexed, rank certificates. -/
private def individualDeleted : List (List ℤ × ℕ) := [
  ([0,0,0,0,4,4,0],7), ([0,0,0,0,4,4,2],3), ([0,0,2,2,4,4,0],1),
  ([0,0,2,2,4,4,2],0), ([2,2,2,2,4,4,0],0),
  ([2,2,2,2,2,2,2],0), ([2,2,2,2,2,2,0],14),
  ([-2,-2,0,0,0,0,0],241), ([-2,0,0,0,0,2,0],237), ([0,0,0,0,2,2,0],220),
  ([0,0,0,0,0,0,-2],345), ([0,0,0,0,0,0,2],324), ([0,0,0,0,0,0,0],605)]

private theorem individualDeleted_spec : ∀ p ∈ individualDeleted, qcRepRank true p.1 = p.2 := by
  obtain ⟨_,r1,_,r2,_,r3,_,r4,_,r5⟩ := qc_root65_batch
  have s := qc_equal_signs.2; have z := qc_equal_signs_z0.2
  have a := high_deleted_241; have b := high_deleted_237; have c := high_deleted_220
  have d := high_deleted_345; have e := high_deleted_324; have f := central_deleted
  intro p hp
  simp only [individualDeleted, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> assumption

private def certifiedDeleted : List (List ℤ × ℕ) :=
  InheritMore.table ++ (delB ++ (delNLight ++ (delNMedium ++ (delNHeavy ++ individualDeleted))))

/-- Test inclusion of (key, rank) pairs; no block ranks are evaluated here. -/
private theorem deleted_coverage : delTable.all (fun p => certifiedDeleted.contains p) = true := by
  decide +kernel

private theorem deleted_table_spec : ∀ p ∈ delTable, qcRepRank true p.1 = p.2 := by
  intro ⟨k,n⟩ hp
  have h := List.contains_iff_mem.mp (List.all_eq_true.mp deleted_coverage (k,n) hp)
  simp only [certifiedDeleted, List.mem_append] at h
  rcases h with h | h | h | h | h | h
  · exact InheritMore.ranks k n h
  · exact delB_spec k n h
  · exact delNLight_spec (k,n) h
  · exact delNMedium_spec (k,n) h
  · exact delNHeavy_spec (k,n) h
  · exact individualDeleted_spec (k,n) h

theorem quartic_certificate : orbitTotal false = 132731 ∧ orbitTotal true = 128448 :=
  quartic_sum_of_tables quartic_full_table deleted_table_spec

end E7Spin12Sp1InstantonComplex
