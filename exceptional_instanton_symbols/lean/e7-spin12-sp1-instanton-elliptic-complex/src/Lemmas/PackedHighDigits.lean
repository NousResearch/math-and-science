import Lemmas.PackedHighChunk
namespace E7Spin12Sp1InstantonComplex.PackedFour
open RankCert
open private hEnd from Lemmas.PackedHighRank
open private entry fast_eq from Lemmas.PackedRank
set_option maxHeartbeats 1500000
def packRow (r : Row) : ℕ := r.foldr (fun p t => (1 + 2*p.1 + (if p.2 < 0 then 1 else 0)) + 67108864*t) 0
def unpackRow : ℕ → ℕ → Row
| 0,_ => []
| f+1,n => if n=0 then [] else let a := (n%67108864)-1; (a/2, if a%2=0 then 1 else -1)::unpackRow f (n/67108864)
theorem high_of_dim (d : Bool) (w : Weight) (m : List Row) (n : ℕ) (hm : batch d w = m) (hr : hDim m = n) : Module.finrank ℂ (qBlock d w) = n := by
  let xs := qcSources w
  let r (i : {x // x ∈ xs}) := row d i.val
  have he : qcZCol d '' {x | x ∈ qcSources w} = Set.range (fun i a => (CubicCert.val (r i) a : ℂ)) := by
    ext v; constructor
    · rintro ⟨x,hx,rfl⟩; exact ⟨⟨x,hx⟩,(entry d x).symm⟩
    · rintro ⟨i,rfl⟩; exact ⟨i.val,i.property,entry d _⟩
  rw [qc_span,he,CubicCert.compressed r xs.attach (by simp)]
  have e : xs.attach.map (fun i => CubicCert.encode (r i)) = batch d w := by simp [batch,r,xs,←fast_eq]
  rw [e,hm]; exact hr
end E7Spin12Sp1InstantonComplex.PackedFour
