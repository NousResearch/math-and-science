import Lemmas.CubicFast
namespace E7Spin12Sp1InstantonComplex.CubicCert
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
def tag (x : ℕ) := (x % 8) ^^^ (x/64 % 8) ^^^ (x/4096 % 8)
def tagP (p : U × G) := let q := (pairs p.2).head!; (p.1.val % 8) ^^^ (q.1.1.val % 8) ^^^ (q.1.2.val % 8)
def liftRow (d : Bool) (p : U × G) := if d then clipCode (fast3 p) else fast3 p
def chosen (s : Bool) := ids3.filter (fun p => !s || p.2.val < 66)
def block (d s : Bool) (b : ℕ) := ((chosen s).filter (fun p => tagP p == b)).map (liftRow d)
def tags := List.range 8
theorem tag_bound : ∀ p : U × G, tagP p ∈ tags := by decide +kernel
theorem rows_union (d s : Bool) : RankCert.space ((chosen s).map (liftRow d)) = RankCert.space (tags.flatMap (block d s)) := by
  unfold RankCert.space; congr 2; ext r; constructor
  · intro h; obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h; exact List.mem_flatMap.mpr ⟨_,tag_bound p,List.mem_map.mpr ⟨p,List.mem_filter.mpr ⟨hp,by simp⟩,rfl⟩⟩
  · intro h; obtain ⟨b,_,h⟩ := List.mem_flatMap.mp h; obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h; exact List.mem_map.mpr ⟨p,(List.mem_filter.mp hp).1,rfl⟩
end E7Spin12Sp1InstantonComplex.CubicCert
