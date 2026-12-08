import Lemmas.PackedFour
namespace E7Spin12Sp1InstantonComplex.PackedFour
open CubicCert
def row (d : Bool) (x : QcRaw) := if d then clipped (row4 x) else row4 x
def fast (d : Bool) (x : QcRaw) := if d then clipCode (fast4 x) else fast4 x
private lemma entry (d : Bool) (x : QcRaw) : qcZCol d x = fun t => (val (row d x) t : ℂ) := by
  have hf (t : IncTuple 4) : (val (row4 x) t) = qcEntry false x t := by
    change val (wedgeRow x.1 (row3 x.2)) t = _
    rw [wedgeRow_spec,row3_spec]; rfl
  cases d
  · funext t; exact congrArg Int.cast (hf t).symm
  · change qcZCol true x = fun t => (val (clipped (row4 x)) t : ℂ)
    rw [←erase_row]; funext t
    change (qcEntry true x t : ℂ) = (if ∃ j, t.val j = 0 then 0 else (val (row4 x) t : ℂ))
    by_cases h : ∃ j, t.val j = 0 <;> simp [h,hf,qcEntry]
private lemma fast_eq (d : Bool) (x : QcRaw) : fast d x = encode (row d x) := by cases d <;> simp [fast,row,fast4_eq,clip_encode]
def batch (d : Bool) (w : Weight) := (qcSources w).map (fast d)
theorem block_rank (d : Bool) (w : Weight) {f n : ℕ} (h : RankCert.rank? f (batch d w) = some n) : Module.finrank ℂ (qBlock d w) = n := by
  let xs := qcSources w
  let r (i : {x // x ∈ xs}) := row d i.val
  have he : qcZCol d '' {x | x ∈ qcSources w} = Set.range (fun i a => (val (r i) a : ℂ)) := by
    ext v; constructor
    · rintro ⟨x,hx,rfl⟩; exact ⟨⟨x,hx⟩,(entry d x).symm⟩
    · rintro ⟨i,rfl⟩; exact ⟨i.val,i.property,entry d _⟩
  rw [qc_span,he,compressed r xs.attach (by simp)]
  have heq : xs.attach.map (fun i => encode (r i)) = batch d w := by simp [batch,r,xs,←fast_eq]
  rw [heq]; exact RankCert.table_rank h
end E7Spin12Sp1InstantonComplex.PackedFour
