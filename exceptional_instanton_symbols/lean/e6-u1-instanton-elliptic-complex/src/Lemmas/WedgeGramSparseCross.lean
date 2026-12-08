import Lemmas.WedgeGramFastReplay
namespace E6InstantonComplex.WGPacked
def axes (g : WGGrade) : List (Fin 54) :=
  let t := g.val % 32
  let shift := if g.val < 32 then 0 else 27
  if t=0 then [Fin.ofNat 54 shift,Fin.ofNat 54 (shift+1),Fin.ofNat 54 (shift+2)] else if t<8 then [] else [Fin.ofNat 54 (t-5+shift)]
private lemma axes_exact : ∀ (g : WGGrade) (r : Fin 54), r ∈ axes g ↔ wgIndexGrade r = g := by decide +kernel
private lemma axes_nodup : ∀ g, (axes g).Nodup := by decide +kernel
private theorem xor_inv (a b c : WGGrade) (h : a ^^^ b = c) : b = a ^^^ c := by subst c; revert a b; decide +kernel
def cross (i j : Fin 54) (k l : TFLabel) := ((axes (wgIndexGrade i ^^^ wgGenGrade k)).map (fun r => tfWeight r * wgEntry k i r * wgEntry l j r)).sum
theorem cross_eq (i j : Fin 54) (k l : TFLabel) : cross i j k l = wgCross i j k l := by
  let g := wgIndexGrade i ^^^ wgGenGrade k
  let f := fun r => tfWeight r * wgEntry k i r * wgEntry l j r
  change ((axes g).map f).sum = ∑ r, f r
  have hx : ∀ r, r ∉ axes g → f r = 0 := by
    intro r hr
    by_cases h : wgEntry k i r = 0
    · simp [f,h]
    · exact (hr ((axes_exact g r).mpr (xor_inv _ _ _ (wgSupport k i r h)))).elim
  rw [←List.sum_toFinset f (axes_nodup g)]
  apply Finset.sum_subset (Finset.subset_univ _); intro r _ hr; exact hx r (by simpa using hr)
end E6InstantonComplex.WGPacked
