import Lemmas.QuarticOrbitReflect
namespace E6Su6Sp1InstantonComplex.RankSlice
set_option maxRecDepth 8192
noncomputable def Fdim (n : ℕ) := Module.finrank ℂ (piece false (fine n))
private theorem reflected (i : ℕ) (h : i < 511) : Fdim (513+i) = Fdim (511-i) := by
  have he := QuarticOrbit.fine_reflect (⟨513+i,by omega⟩ : Fin 1024)
  change Fdim (513+i) = Fdim ((1024-(513+i))%1024) at he
  rwa [show (1024-(513+i))%1024 = 511-i by omega] at he
noncomputable def segmentRank (s n : ℕ) := ((List.range' s n).map Fdim).sum
theorem seg_split (s n m : ℕ) : segmentRank s (n+m) = segmentRank s n + segmentRank (s+n) m := by
  simp only [segmentRank,←List.range'_append, Nat.one_mul,List.map_append,List.sum_append]
private theorem tail_mirror : segmentRank 513 511 = segmentRank 1 511 := by
  unfold segmentRank
  rw [←List.sum_reverse ((List.range' 1 511).map Fdim),←List.map_reverse,List.reverse_range',List.range'_eq_map_range,List.map_map,List.map_map]
  apply congrArg List.sum; apply List.map_congr_left; intro i hi; exact reflected i (List.mem_range.mp hi)
theorem half_blocks : Module.finrank ℂ C4a = Fdim 0 + 2 * segmentRank 1 511 + Fdim 512 := by
  have h := fine_total false
  change Module.finrank ℂ C4a = ((List.range 1024).map Fdim).sum at h
  rw [List.range_eq_range'] at h
  change Module.finrank ℂ C4a = segmentRank 0 1024 at h
  have a : segmentRank 0 1024 = segmentRank 0 513 + segmentRank 513 511 := by simpa only [Nat.reduceAdd] using seg_split 0 513 511
  have c : segmentRank 0 513 = segmentRank 0 512 + segmentRank 512 1 := by simpa only [Nat.reduceAdd] using seg_split 0 512 1
  have d : segmentRank 0 512 = segmentRank 0 1 + segmentRank 1 511 := by simpa only [Nat.reduceAdd] using seg_split 0 1 511
  have e (i : ℕ) : segmentRank i 1 = Fdim i := by simp [segmentRank,List.range'_one]
  rw [a,c,d,e,e,tail_mirror] at h; omega
end E6Su6Sp1InstantonComplex.RankSlice
