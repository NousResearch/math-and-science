import Lemmas.QcPacked
import Lemmas.QcImage
namespace E7Su8InstantonComplex.QcPacked
open CubicCert
def row (d : Bool) (x : QcRaw) := if d then clipped (row4 x) else row4 x
def fast (d : Bool) (x : QcRaw) := if d then clipCode (fast4 x) else fast4 x
private lemma entry (d : Bool) (p : QcIx) : qcCol d p = fun t => (val (row d (qcRaw p)) t : ℂ) := by
  have he : qcCol false p = fun t => (val (row4 (qcRaw p)) t : ℂ) := by
    change cwedge (Pi.single (p.1.val 0) 1) (cwedge (Pi.single (p.1.val 1) 1) (fun u => (z2 p.2 u : ℂ))) = _
    rw [zWedge_spec,zWedge_spec]; funext t; apply congrArg Int.cast; rw [row4,wedgeRow_spec,row3_spec]; rfl
  cases d; exact he; change erase 0 (qcCol false p) = fun t => (val (clipped _) t : ℂ); rw [he,erase_row]
private theorem fast_eq (d : Bool) (x : QcRaw) (hp : pairs x.2.2 = (row2 x.2.2).map atom) : fast d x = encode (row d x) := by cases d <;> simp [fast,row,fast4_eq _ hp,clip_encode]
theorem block_rank {w : QcWeight} {xs : List QcRaw} (d : Bool) {f n : ℕ} (hm : qcRaw '' {p | qcSource p = w} = {x | x ∈ xs}) (hp : ∀ x ∈ xs, pairs x.2.2 = (row2 x.2.2).map atom) (hr : LowRankCert.rank? f (xs.map (fast d)) = some n) : Module.finrank ℂ (qcBlock d w) = n := by
  let r (i : {x // x ∈ xs}) := row d i.val
  have he : qcCol d '' {p | qcSource p = w} = Set.range (fun i a => (val (r i) a : ℂ)) := by
    ext v; constructor
    · rintro ⟨p,hp',rfl⟩; have h : qcRaw p ∈ xs := by change qcRaw p ∈ {x | x ∈ xs}; rw [←hm]; exact ⟨p,hp',rfl⟩
      exact ⟨⟨qcRaw p,h⟩,(entry d p).symm⟩
    · rintro ⟨i,rfl⟩; have h := i.property; change i.val ∈ {x | x ∈ xs} at h; rw [←hm] at h; obtain ⟨p,hp',hh⟩ := h; exact ⟨p,hp',by rw [entry]; change (fun t => (val (row d (qcRaw p)) t : ℂ)) = _; rw [hh]⟩
  change Module.finrank ℂ (Submodule.span ℂ _) = n
  rw [he,compressed r xs.attach (by simp)]
  have eq : xs.attach.map (fun i => encode (r i)) = xs.map (fast d) := by
    calc
      _ = xs.attach.map (fun i => fast d i.val) := List.map_congr_left (by intro i _; exact (fast_eq d i.val (hp i.val i.property)).symm)
      _ = _ := by simp
  rw [eq]; exact LowRankCert.table_rank hr
end E7Su8InstantonComplex.QcPacked
