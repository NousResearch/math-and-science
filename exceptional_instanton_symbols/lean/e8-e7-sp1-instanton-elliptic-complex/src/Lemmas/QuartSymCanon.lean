import Lemmas.QuartSymBridge
namespace E8E7Sp1InstantonComplex.QuartSym
private def layer : List (Fin 9) := [0,1,2,3,4,5,6]
private def layerD : List (Fin 9) := [0,2,3,4,5,6]
private def single (q : Fin 9) (v : Profile) := if v q > v (Fin.ofNat 9 (q.val+1)) then moveW q v else v
private def resort (d : Bool) (v : Profile) := let L := if d then layerD else layer; ((List.replicate 8 L).flatten).foldl (fun u q => single q u) v
private def settle (v : Profile) := if v 8 > 12 then moveW 8 v else v
def normalProfile (d : Bool) (v : Profile) : Profile := if d then resort true v else let u := settle v; let a := resort false u; let b := resort false (moveW 7 u); if encodeW a ≤ encodeW b then a else b
private lemma simpleRank (d : Bool) (q : Fin 9) (v : Profile) (h : d = false ∨ axMove q 0 = 0) : blockRank d (encodeW (moveW q v)) = blockRank d (encodeW v) := block_orbit d [q] v h
private lemma passRank (d : Bool) (qs : List (Fin 9)) (hq : ∀ q ∈ qs, d = false ∨ axMove q 0 = 0) (v : Profile) : blockRank d (encodeW (qs.foldl (fun u q => single q u) v)) = blockRank d (encodeW v) := by
  induction qs generalizing v with
  | nil => rfl
  | cons q qs ih =>
    rw [List.foldl_cons,ih (fun g hg => hq g (List.mem_cons_of_mem q hg))]
    unfold single; split; exact simpleRank d q v (hq q (by simp)); rfl
private lemma resortRank (d : Bool) (v : Profile) : blockRank d (encodeW (resort d v)) = blockRank d (encodeW v) := by
  apply passRank
  cases d
  · intro _ _; exact Or.inl rfl
  · have hh : ∀ q : Fin 9, q ∈ (List.replicate 8 layerD).flatten → axMove q 0 = 0 := by decide +kernel
    exact fun q h => Or.inr (hh q h)
theorem normal_rank (d : Bool) (v : Profile) : blockRank d (encodeW (normalProfile d v)) = blockRank d (encodeW v) := by
  cases d
  · have h : blockRank false (encodeW (settle v)) = blockRank false (encodeW v) := by unfold settle; split; exact simpleRank false 8 v (.inl rfl); rfl
    simp only [normalProfile,Bool.false_eq_true,ite_false]; split
    · exact (resortRank _ _).trans h
    · exact (resortRank _ _).trans ((simpleRank false 7 _ (.inl rfl)).trans h)
  · exact resortRank true v
def decodeW (n : ℕ) : Profile := fun j => Fin.ofNat 25 (n / 32^j.val % 32)
def canonKey (d : Bool) (n : ℕ) := let v := decodeW n; if encodeW v = n then encodeW (normalProfile d v) else n
theorem canon_rank (d : Bool) (n : ℕ) : blockRank d (canonKey d n) = blockRank d n := by
  unfold canonKey; dsimp only; split <;> rename_i h
  · exact (normal_rank _ _).trans (congrArg (blockRank d) h)
  · rfl
end E8E7Sp1InstantonComplex.QuartSym
