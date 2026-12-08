import Lemmas.WalshQuarticNumericGroups
import Lemmas.WalshSparseSupport
import Lemmas.SparseRankKeys
import Lemmas.QuarticOrbit

namespace Spin10InstantonComplex.WQ
open SparseRank

private def encodeCol (xs : Col WKey) : Col Nat := xs.map fun p => (mask p.1,p.2)

private theorem encode_coord (xs : Col WKey) (s : WKey) :
    coord (mask s) (encodeCol xs) = coord s xs := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    rcases p with ⟨t,v⟩
    simpa only [encodeCol,List.map_cons,coord,mask_inj.eq_iff] using congrArg ((if s = t then v else 0) + ·) ih

private theorem encode_absent (xs : Col WKey) (r : Nat) (hr : r ∉ Set.range mask) :
    coord r (encodeCol xs) = 0 := by
  apply coord_of_absent
  intro p hp he
  obtain ⟨q,_,rfl⟩ := List.mem_map.mp hp
  exact hr ⟨q.1,he⟩

private theorem encode_cols (d : Bool) (xs : Col WKey) :
    (xs.filterMap fun (s,x) => if d && decide (0 ∈ s) then none else some (mask s,x)) =
      encodeCol (if d then xs.filter (fun p => decide (0 ∉ p.1)) else xs) := by
  induction xs with
  | nil => cases d <;> rfl
  | cons p xs ih =>
    rcases p with ⟨s,v⟩
    cases d <;> by_cases hs : 0 ∈ s <;> simp [hs,encodeCol] at ih ⊢ <;> exact ih

private theorem mask_rank_of_repr {I : Type} (js : List (tailIdx 2)) (d : Bool)
    (key : I → WKey) (cs : tailIdx 2 → Col WKey) (Z : I → tailIdx 2 → ℤ)
    (hc : ∀ g, col d g = encodeCol (cs g))
    (repr : ∀ g i, coord (key i) (cs g) = (Z i g : ℚ))
    (outside : ∀ g s, s ∉ Set.range key → coord s (cs g) = 0) :
    rank (js.map (col d)) = Module.finrank ℂ (Submodule.span ℂ ((fun j i => (Z i j : ℂ)) '' {g | g ∈ js})) := by
  classical
  let J := ↥js.toFinset
  let A : Matrix I J ℤ := fun i j => Z i j.val
  let idx : List J := js.attachWith (· ∈ js.toFinset) (fun _ hx => List.mem_toFinset.mpr hx)
  have cover (j : J) : j ∈ idx := (List.mem_attachWith _ _).mpr (List.mem_toFinset.mp j.property)
  have hm : idx.map (fun j => col d j.val) = js.map (col d) := by
    dsimp only [idx]; rw [List.map_attachWith_eq_pmap]; exact List.pmap_eq_map _
  have hr := rank_matrix_keys ℂ A (fun i => mask (key i)) (fun j => col d j.val) idx cover
    (fun j i => by rw [hc,encode_coord]; exact repr j.val i)
    (fun j r h => by
      rw [hc]
      by_cases hs : r ∈ Set.range mask
      · obtain ⟨s,rfl⟩ := hs
        rw [encode_coord]; exact outside j.val s (by rintro ⟨i,rfl⟩; exact h ⟨i,rfl⟩)
      · exact encode_absent _ _ hs)
  have hJ : Set.range (Subtype.val : J → tailIdx 2) = {g | g ∈ js} := by ext; simp
  rw [← hm,← hr,Matrix.rank_eq_finrank_span_cols]
  change Module.finrank ℂ (Submodule.span ℂ (Set.range ((fun j i => (Z i j : ℂ)) ∘ (Subtype.val : J → tailIdx 2)))) = _
  rw [Set.range_comp,hJ]

/-- Bit-mask elimination computes the ranks of any selected quartic Walsh columns,
    before and after deleting all rows containing slot zero. -/
theorem mask_block_rank (js : List (tailIdx 2)) :
    (SparseRank.rank (js.map (col false)), SparseRank.rank (js.map (col true))) =
    (Module.finrank ℂ (QOrbit.space 2 {g | g ∈ js}),
     Module.finrank ℂ ((QOrbit.space 2 {g | g ∈ js}).map (delProj 4))) := by
  apply Prod.ext
  · exact mask_rank_of_repr js false (@wKey 4) (wSparse 2) (fun i g => walshZ 2 g i)
      (fun g => encode_cols false (wSparse 2 g)) (wSparse_coord 2) (wSparse_outside 2)
  · dsimp only [Prod.snd]
    rw [QOrbit.space,Submodule.map_span,Set.image_image]
    exact mask_rank_of_repr js true (fun i : DelRow 4 => wKey (delLift i)) (wSparseDelete 0 2)
      (fun i g => walshZ 2 g (delLift i)) (fun g => encode_cols true (wSparse 2 g))
      (wSparseDelete_delLift 2) (wSparseDelete_outside 2)

end Spin10InstantonComplex.WQ
