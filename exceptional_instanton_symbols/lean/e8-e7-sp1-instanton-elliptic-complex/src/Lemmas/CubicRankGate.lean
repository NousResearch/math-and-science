import Lemmas.CubicGlobalBridge
namespace E8E7Sp1InstantonComplex.CubicDictionary
def countBlocks (f : ℕ) (e d : Bool) : List ℕ → Option ℕ
| [] => some 0
| w::ws => (Replay.cubBlock d e w |> Sparse.rank? f).bind (fun a => (countBlocks f e d ws).map (fun b => a+b))
private lemma sum_spec (f : ℕ) (e d : Bool) (ws : List ℕ) {n : ℕ} (h : countBlocks f e d ws = some n) : (ws.map fun w => Module.finrank ℂ (Sparse.space (Replay.cubBlock d e w))).sum = n := by
  induction ws generalizing n with
  | nil => simpa [countBlocks] using h
  | cons w ws ih =>
    unfold countBlocks at h; obtain ⟨a,ha,hh⟩ := Option.bind_eq_some_iff.mp h
    cases hb : countBlocks f e d ws with
    | none => simp [hb] at hh
    | some b => simp [hb] at hh; simpa [Sparse.table_rank ha,ih hb] using hh
theorem ideal_rank_of_blocks (f : ℕ) (e d : Bool) {n} (h : countBlocks f e d (keys e) = some n) : idealDim e 3 d = n := (ideal_block_sum e d).trans (sum_spec f e d _ h)
def fastRows (e d : Bool) := (sources e).map fun p => Replay.row3 d (RankRows.gen e p.2) p.1.val
theorem ideal_fast (e d : Bool) : idealDim e 3 d = Module.finrank ℂ (Sparse.space (fastRows e d)) := by
  rw [idealDim_packed]; apply congrArg (fun S : Submodule ℂ (ℕ → ℂ) => Module.finrank ℂ S)
  unfold Sparse.space; apply congrArg (Submodule.span ℂ); ext x
  have HV (p : P e) : Sparse.vec (encode (raw e d p)) = Sparse.vec (Replay.row3 d (RankRows.gen e p.2) p.1.val) := by
    funext j; exact congrArg (Int.cast : ℤ → ℂ) (((row3_perm d e p (Replay.pairs_eq _)).map (fun q : ℕ × ℤ => if q.1=j then q.2 else 0)).sum_eq)
  constructor <;> rintro ⟨r,hr,rfl⟩ <;> obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hr
  · exact ⟨_,List.mem_map.mpr ⟨p,hp,rfl⟩,(HV p).symm⟩
  · exact ⟨_,List.mem_map.mpr ⟨p,hp,rfl⟩,HV p⟩
theorem ideal_rank_of_replay (f : ℕ) (e d : Bool) {n} (h : Sparse.rank? f (fastRows e d) = some n) : idealDim e 3 d = n := (ideal_fast e d).trans (Sparse.table_rank h)
end E8E7Sp1InstantonComplex.CubicDictionary
