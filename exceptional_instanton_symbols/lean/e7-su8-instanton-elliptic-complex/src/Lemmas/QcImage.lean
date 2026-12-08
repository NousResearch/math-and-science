import Lemmas.QcTabs
namespace E7Su8InstantonComplex
def qcRawWt (x : QcRaw) : QcWeight := qcVar x.1 + qcVar x.2.1 + qcGen x.2.2
def qcValid (x : QcRaw) := x.1 < x.2.1
def qcUnraw (x : QcRaw) (h : x.1 < x.2.1) : QcIx := (⟨![x.1,x.2.1],Fin.strictMono_iff_lt_succ.mpr (by intro j; fin_cases j; exact h)⟩,x.2.2)
def qcSrcOK (w : QcWeight) (xs : List QcRaw) := xs.all fun x => decide (x.1 < x.2.1 ∧ qcRawWt x = w)
theorem qc_image_eq (w : QcWeight) (xs : List QcRaw) (hx : qcSrc (qcPack w) = xs) (hv : qcSrcOK w xs = true) : qcRaw '' {p | qcSource p = w} = {x | x ∈ xs} := by
  ext x; constructor
  · rintro ⟨p,hp,rfl⟩; rw [←hx]; exact qc_src_cover p hp
  · intro hm; have h := of_decide_eq_true (List.all_eq_true.mp hv x hm); exact ⟨qcUnraw x h.1,h.2,by rfl⟩
end E7Su8InstantonComplex
