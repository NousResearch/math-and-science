import Lemmas.QuartDelHiClip
namespace E8E7Sp1InstantonComplex.Replay.QuartNum.LowDel
open Sparse
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
set_option Elab.async false
def cutR (r : Row) := r.filter (fun q => q.1 %112 != 0)
def cutMap : (Nat → ℂ) →ₗ[ℂ] (Nat → ℂ) := LinearMap.pi fun j => if j %112 != 0 then LinearMap.proj j else 0
lemma cut_vec (r : Row) : cutMap (vec r) = vec (cutR r) := by
  funext j; simp only [cutMap,LinearMap.pi_apply,ite_apply,LinearMap.proj_apply,LinearMap.zero_apply]
  induction r with
  | nil => simp [cutR,vec,val]
  | cons p rs ih =>
    rcases p with ⟨k,v⟩
    by_cases h : k%112 != 0 <;> by_cases b : j%112 != 0 <;> by_cases e : k=j <;> simp_all [cutR,vec,val,List.filter_cons]
lemma cut_space (rs : List Row) : (space rs).map cutMap = space (rs.map cutR) := by
  unfold space; rw [Submodule.map_span]; congr 1; ext v; constructor
  · rintro ⟨_,⟨r,hr,rfl⟩,rfl⟩; exact ⟨_,List.mem_map.mpr ⟨r,hr,rfl⟩,(cut_vec r).symm⟩
  · rintro ⟨_,hm,rfl⟩; obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hm; exact ⟨_,⟨r,hr,rfl⟩,cut_vec r⟩
lemma prune (rs : List Row) : space (rs.filter (fun r => !r.isEmpty)) = space rs := by
  apply le_antisymm
  · apply Submodule.span_le.mpr; rintro _ ⟨r,hr,rfl⟩; exact Submodule.subset_span ⟨r,(List.mem_filter.mp hr).1,rfl⟩
  · apply Submodule.span_le.mpr; rintro _ ⟨r,hr,rfl⟩; cases r with
    | nil => exact (show vec [] = 0 by ext; simp [vec,val]) ▸ (Submodule.zero_mem _)
    | cons p r => exact Submodule.subset_span ⟨_,List.mem_filter.mpr ⟨hr,rfl⟩,rfl⟩
def chk (w : Nat) := ((MP.rows false w).map cutR).filter (fun r => !r.isEmpty) == ((MP.rows true w).filter (fun r => !r.isEmpty))
def lost (w : Nat) := ((MP.aids false w).filter (fun x => x.2.1==0)).map (fun (g,a,b) => MP.ar4 false g a b)
lemma lost_mem {w : Nat} {r : Row} (h : r ∈ lost w) : r ∈ MP.rows false w := by
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h; exact List.mem_map.mpr ⟨x,(List.mem_filter.mp hx).1,rfl⟩
lemma lostBound {w : Nat} (hc : chk w = true) (hz : (lost w).all (fun r => (cutR r).isEmpty) = true) : QuartSym.blockRank true w + Module.finrank ℂ (space (lost w)) ≤ QuartSym.blockRank false w := by
  let rs := MP.rows false w; let S := space rs
  have : Module.Finite ℂ S := Module.Finite.span_of_finite ℂ (rs.finite_toSet.image vec)
  have he : S.map cutMap = space (MP.rows true w) := by rw [cut_space,←prune (rs.map cutR),←prune (MP.rows true w)]; exact congrArg space (beq_iff_eq.mp hc)
  have hl : space (lost w) ≤ S ⊓ cutMap.ker := by
    apply Submodule.span_le.mpr; rintro _ ⟨r,hr,rfl⟩; refine ⟨Submodule.subset_span ⟨r,lost_mem hr,rfl⟩,?_⟩
    change cutMap (vec r) = 0; rw [cut_vec,List.isEmpty_iff.mp (List.all_eq_true.mp hz _ hr)]; ext; simp [vec,val]
  have eqn := (cutMap.domRestrict S).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict,LinearMap.ker_domRestrict,←Submodule.finrank_map_subtype_eq S,Submodule.map_comap_subtype,he] at eqn
  change Module.finrank ℂ (space (quartBlock true w)) + _ ≤ Module.finrank ℂ (space (quartBlock false w))
  rw [blockEq,MP.same,blockEq,MP.same,←eqn]
  exact Nat.add_le_add_left (Submodule.finrank_mono hl) _
end E8E7Sp1InstantonComplex.Replay.QuartNum.LowDel
