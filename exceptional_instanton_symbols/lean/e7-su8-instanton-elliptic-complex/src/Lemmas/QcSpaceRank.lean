import Lemmas.QcCert
open private entry fast_eq from Lemmas.QcPackedRank
open private image from Lemmas.QcCert
namespace E7Su8InstantonComplex.QcPacked
open CubicCert
theorem block_finrank_space (w : QcWeight) (xs : List QcRaw) (d : Bool) (hx : qcList (qcPack w) = xs) (hv : qcSrcOK w xs = true) : Module.finrank ℂ (qcBlock d w) = Module.finrank ℂ (LowRankCert.space (xs.map (fast d))) := by
  have hm := image w xs hx hv
  let r (i : {x // x ∈ xs}) := row d i.val
  have he : qcCol d '' {p | qcSource p = w} = Set.range (fun i a => (val (r i) a : ℂ)) := by
    ext v; constructor
    · rintro ⟨p,hp',rfl⟩; have h : qcRaw p ∈ xs := by change qcRaw p ∈ {x | x ∈ xs}; rw [←hm]; exact ⟨p,hp',rfl⟩
      exact ⟨⟨qcRaw p,h⟩,(entry d p).symm⟩
    · rintro ⟨i,rfl⟩; have h := i.property; change i.val ∈ {x | x ∈ xs} at h; rw [←hm] at h; obtain ⟨p,hp',hh⟩ := h; exact ⟨p,hp',by rw [entry]; change (fun t => (val (row d (qcRaw p)) t : ℂ)) = _; rw [hh]⟩
  change Module.finrank ℂ (Submodule.span ℂ _) = _
  rw [he,compressed r xs.attach (by simp)]
  have eq : xs.attach.map (fun i => encode (r i)) = xs.map (fast d) := by
    calc
      _ = xs.attach.map (fun i => fast d i.val) := List.map_congr_left (by intro i _; exact (fast_eq d i.val (pairs_eq _)).symm)
      _ = _ := by simp
  rw [eq]
end E7Su8InstantonComplex.QcPacked
