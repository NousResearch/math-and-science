import Lemmas.QuarticOrbitAction
namespace E6Su6Sp1InstantonComplex.QuarticOrbit
open RankSlice RankExterior RankBridge
open private supp4 inSlice from Lemmas.RankQuarticBlocks
set_option maxHeartbeats 6000000
/-- A projected weight fiber is the span of precisely the source columns carrying that weight. -/
theorem cut_span (P : IncTuple 4 → Prop) (l : List Ix) (h : ∀ p t, column p t ≠ 0 → (P t ↔ p ∈ l)) : cut P = subspace l := by
  classical
  change (Submodule.map (mask P) C4a) = _
  rw [quartic_sparse_span,Submodule.map_span]; apply le_antisymm
  · apply Submodule.span_le.mpr; rintro _ ⟨_,⟨p,rfl⟩,rfl⟩; by_cases hp : p ∈ l
    · have he : mask P (column p) = column p := by
        funext t; change (if P t then _ else 0) = _; split_ifs with ht; · rfl
        by_contra hn; exact ht ((h p t (Ne.symm hn)).2 hp)
      rw [he]; exact Submodule.subset_span ⟨p,hp,rfl⟩
    · have he : mask P (column p) = 0 := by
        funext t; change (if P t then _ else 0) = 0; split_ifs with ht
        · by_contra hn; exact hp ((h p t hn).1 ht)
        · rfl
      rw [he]; exact Submodule.zero_mem _
  · apply Submodule.span_le.mpr; rintro _ ⟨p,hp,rfl⟩
    apply Submodule.subset_span; refine ⟨column p,⟨p,rfl⟩,?_⟩
    funext t; change (if P t then _ else 0) = _; split_ifs with ht; · rfl
    by_contra hn; exact ht ((h p t (Ne.symm hn)).2 hp)
private theorem fine_cut (b : ℕ) : cut (fun t => tag 1024 t = b) = piece false (fine b) := by
  apply cut_span; intro p t hn; rw [fine_mem]; have he : tW t = colW p := by_contra fun hh => hn (supp4 p t hh)
  simp [tag,cg,he]
private theorem flip_letter : ∀ i, wt (axisPerm 2 i) = -wt i := by decide +kernel
private theorem flip_weight (t : IncTuple 4) : tW (sortedAxis 2 t) = -tW t := by
  let e := Tuple.sort (axisPerm 2 ∘ t.val)
  change (∑ j,wt (axisPerm 2 (t.val (e j)))) = - ∑ j,wt (t.val j)
  simp only [flip_letter,Finset.sum_neg_distrib]; rw [Equiv.sum_comp e (fun j => wt (t.val j))]
theorem fine_reflect (b : Fin 1024) : Module.finrank ℂ (piece false (fine b.val)) = Module.finrank ℂ (piece false (fine ((1024-b.val)%1024))) := by
  rw [←fine_cut,←fine_cut]; apply cut_step 2; intro t
  unfold tag; rw [flip_weight]; change (tW t % (1024:ℤ)).toNat = (1024-b.val)%1024 ↔ ((-tW t) % (1024:ℤ)).toNat = b.val
  have hb := b.isLt; omega
end E6Su6Sp1InstantonComplex.QuarticOrbit
