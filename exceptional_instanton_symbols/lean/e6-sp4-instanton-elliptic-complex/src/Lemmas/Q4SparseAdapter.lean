import Lemmas.Q4CertTotal
import Lemmas.ThreePack
namespace E6Sp4InstantonComplex
open ThreeRow
namespace QuarticSparse
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
attribute [local irreducible] cwedge zWedge wedgeRow row3 splitEntry q4Block q4Matrix q4Source q4Row
def row (p : Q4Ix) : Row (IncTuple 4) := wedgeRow (p.1.val 0) (row3 (p.1.val 1,p.2))
def out (d : Bool) (p : Q4Ix) := if d then clipped (row p) else row p
theorem row_eq (d : Bool) (p : Q4Ix) : (fun t => (val (out d p) t : ℂ)) = q4Col d p := by
  have he : (fun t => (val (row p) t : ℂ)) = q4Col false p := by
    change _ = cwedge (Pi.single (p.1.val 0) 1) (cwedge (Pi.single (p.1.val 1) 1) (fun t => (z2 p.2 t : ℂ)))
    rw [zWedge_spec,zWedge_spec]
    funext t; apply congrArg (Int.cast : ℤ → ℂ)
    rw [row,wedgeRow_spec,row3_spec]; rfl
  cases d
  · exact he
  · rw [show out true p = clipped (row p) from rfl,←erase_row,he]; rfl
theorem block_certificate (d : Bool) (w : Q4Weight) (src : List (Q4Src w)) (cover : ∀ p, p ∈ src) {n fuel : ℕ} (h : ThreeEC.rank? fuel (src.map (fun p => encode (out d p.val))) = some n) : (q4Matrix d w).rank = n := by
  rw [←q4_block_matrix_rank]
  have he : q4Block d w = Submodule.span ℂ (Set.range (fun (p : Q4Src w) t => (val (out d p.val) t : ℂ))) := by
    unfold q4Block; congr 1; ext a; constructor
    · rintro ⟨p,hp,rfl⟩; exact ⟨⟨p,hp⟩,row_eq d p⟩
    · rintro ⟨p,rfl⟩; exact ⟨p.val,p.property,(row_eq d p.val).symm⟩
  rw [he,compressed (fun (p : Q4Src w) => out d p.val) src cover]
  exact ThreeEC.table_rank h
end QuarticSparse
end E6Sp4InstantonComplex
