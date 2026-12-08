import Lemmas.QuartSymPacked
import Lemmas.QuartSymChart
namespace E8E7Sp1InstantonComplex.QuartSym
open CubicDictionary QuarticDictionary
noncomputable section
abbrev blockRank (d : Bool) (n : ℕ) := Module.finrank ℂ (Sparse.space (Replay.quartBlock d n))
private lemma samevec (d : Bool) (n : ℕ) (p : Src) : Sparse.vec (encode (rawAt d n p)) = Sparse.vec (if tagS p = n then rt d p else []) := by
  by_cases h : tag4 p = n
  · change Sparse.vec (encode (if tag4 p = n then raw4 false d p else [])) = Sparse.vec (if tag4 p = n then rt d p else [])
    rw [ite_eq_left h,ite_eq_left h]; funext j
    exact congrArg (Int.cast : ℤ → ℂ) (((row4_perm false d p).map (fun q : ℕ × ℤ => if q.1=j then q.2 else 0)).sum_eq)
  · change Sparse.vec (encode (if tag4 p = n then raw4 false d p else [])) = Sparse.vec (if tag4 p = n then rt d p else [])
    rw [ite_eq_right h,ite_eq_right h]; rfl
theorem sector_eq_block (d : Bool) (n : ℕ) : sectorRank d 0 n = blockRank d n := by
  rw [sector_packed,blockRank,←chart_space]
  apply congrArg (fun S : Submodule ℂ (ℕ → ℂ) => Module.finrank ℂ S)
  unfold Sparse.space; apply congrArg (Submodule.span ℂ); ext x
  constructor <;> rintro ⟨r,hr,rfl⟩ <;> obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hr
  · exact ⟨_,List.mem_map.mpr ⟨p,hp,rfl⟩,(samevec d n p).symm⟩
  · exact ⟨_,List.mem_map.mpr ⟨p,hp,rfl⟩,samevec d n p⟩
theorem block_orbit (d : Bool) (qs : List (Fin 9)) (v : Profile) (h : d = false ∨ wordAxis qs 0 = 0) : blockRank d (encodeW (wordW qs v)) = blockRank d (encodeW v) := by
  simpa only [sector_eq_block] using sector_orbit d qs v h
end
end E8E7Sp1InstantonComplex.QuartSym
