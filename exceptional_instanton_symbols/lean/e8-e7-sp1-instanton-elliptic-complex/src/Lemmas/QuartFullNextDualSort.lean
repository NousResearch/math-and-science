import Lemmas.QuartFullNextDual
import Lemmas.QuartNumPackedChunks
namespace E8E7Sp1InstantonComplex.Replay.QuartNum.Dual
open Sparse
def sortRows (rs : List Row) := let s := (tr 0 rs).toList.map Prod.snd; (List.range 10).flatMap (fun n => s.filter (fun r => r.length == n)) ++ s.filter (fun r => 10 ≤ r.length)
lemma sort_dim (rs : List Row) : Module.finrank ℂ (space rs) = Module.finrank ℂ (space (sortRows rs)) := by
  have hh : {r : Row | r ∈ dual rs} = {r : Row | r ∈ sortRows rs} := by
    ext r; change r ∈ dual rs ↔ r ∈ sortRows rs
    rw [dual,(List.mergeSort_perm _ _).mem_iff]; simp only [sortRows,List.mem_append,List.mem_filter,List.mem_flatMap,List.mem_range,beq_iff_eq,decide_eq_true_eq]
    constructor
    · intro h; by_cases hl : r.length < 10
      · exact Or.inl ⟨r.length,hl,h,rfl⟩
      · exact Or.inr ⟨h,by omega⟩
    · rintro (⟨_,_,h,_⟩|⟨h,_⟩) <;> exact h
  rw [dual_dim]; unfold space; rw [hh]
end E8E7Sp1InstantonComplex.Replay.QuartNum.Dual
