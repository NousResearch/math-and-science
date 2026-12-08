import Lemmas.QuarticExactWeight
import Lemmas.QuarticSorted
namespace E6Su6Sp1InstantonComplex.RankSlice
open RankExterior
open private square erase_self from Lemmas.QuarticSorted
private theorem col_w (a b : U) (g : G) : column (a,b,g) = cwedge (Pi.single a (1:ℂ)) (cwedge (Pi.single b (1:ℂ)) (splitForm g)) := by
  change (fun t => (val (row4 (a,b,g)) t : ℂ)) = _
  simp only [row4_spec]; symm
  change cwedge _ (cwedge _ (fun t => (z2 g t : ℂ))) = _
  rw [zWedge_spec,zWedge_spec]; rfl
private def view (d : Bool) (p : Ix) : CF 4 := if d then erase 0 (column p) else column p
private theorem piece_span (d : Bool) (l : List Ix) : piece d l = Submodule.span ℂ (view d '' {p | p ∈ l}) := by
  cases d <;> simp only [piece,subspace,Bool.false_eq_true,ite_true,ite_false,Submodule.map_span,Set.image_image] <;> rfl
def select (d : Bool) (p : Ix) := decide (p.1 < p.2.1) && (!d || decide (p.1 ≠ 0))
private theorem tag_swap (a b : U) (g : G) : cg 1024 (a,b,g) = cg 1024 (b,a,g) := by simp [cg,colW,add_left_comm]
theorem screened_piece (d : Bool) (b : ℕ) (l : List Ix) (hl : ∀ p : Ix, p ∈ l ↔ cg 1024 p = b ∧ select d p = true) : piece d (fine b) = piece d l := by
  rw [piece_span,piece_span]; apply le_antisymm
  · apply Submodule.span_le.mpr; rintro _ ⟨⟨a,c,g⟩,hp,rfl⟩
    replace hp := (fine_mem _ _).mp hp
    have fw (i j : U) (hij : i<j) (ht : cg 1024 (i,j,g) = b) : view d (i,j,g) ∈ Submodule.span ℂ (view d '' {p | p ∈ l}) := by
      by_cases h : select d (i,j,g) = true
      · exact Submodule.subset_span ⟨_,(hl _).mpr ⟨ht,h⟩,rfl⟩
      · cases d
        · simp [select,hij] at h
        · have hi : i=0 := by simpa [select,hij] using h
          subst i; simp [view,col_w,erase_self]
    rcases lt_trichotomy a c with hac|rfl|hca
    · exact fw _ _ hac hp
    · cases d <;> simp [view,col_w,square]
    · have hrev : view d (a,c,g) = -view d (c,a,g) := by cases d <;> simp only [view,Bool.false_eq_true,ite_true,ite_false,col_w,QuarticRows.anticomm (Pi.single a (1:ℂ)) (Pi.single c (1:ℂ)),map_neg]
      rw [hrev]; exact Submodule.neg_mem _ (fw _ _ hca ((tag_swap c a g).trans hp))
  · apply Submodule.span_mono; apply Set.image_mono; intro p hp; exact (fine_mem _ _).mpr ((hl _).mp hp).1
end E6Su6Sp1InstantonComplex.RankSlice
