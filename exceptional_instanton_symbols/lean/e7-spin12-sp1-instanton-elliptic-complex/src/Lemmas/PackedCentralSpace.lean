import Lemmas.PackedCentralInput
open private entry fast_eq from Lemmas.PackedRank
namespace E7Spin12Sp1InstantonComplex.PackedFour
open CubicCert
theorem central_space (d : Bool) : Module.finrank ℂ (qBlock d centralW) = Module.finrank ℂ (RankCert.space (centralSrc.map (fast d))) := by
  let xs := qcSources centralW
  let r (i : {x // x ∈ xs}) := row d i.val
  have he : qcZCol d '' {x | x ∈ qcSources centralW} = Set.range (fun i a => (val (r i) a : ℂ)) := by
    ext v; constructor
    · rintro ⟨x,hx,rfl⟩; exact ⟨⟨x,hx⟩,(entry d x).symm⟩
    · rintro ⟨i,rfl⟩; exact ⟨i.val,i.property,entry d _⟩
  rw [qc_span,he,compressed r xs.attach (by simp)]
  have heq : xs.attach.map (fun i => encode (r i)) = centralSrc.map (fast d) := by simp [r,xs,←fast_eq,central_source_eq]
  rw [heq]
end E7Spin12Sp1InstantonComplex.PackedFour
