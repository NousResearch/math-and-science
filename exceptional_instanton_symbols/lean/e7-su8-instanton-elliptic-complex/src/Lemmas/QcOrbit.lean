import Lemmas.QcProfile
namespace E7Su8InstantonComplex
def qcKey (d : Bool) (w : QcWeight) : List ℤ := let l := List.ofFn w; if d then (l.take 4).mergeSort ++ (l.drop 4).mergeSort else l.mergeSort
def qcRep (l : List ℤ) : QcWeight := fun i => l.getD i.val 0
noncomputable def qcOrbitTotal (d : Bool) : ℕ := ∑ k ∈ qcWeights.image (qcKey d), (qcWeights.filter (fun w => qcKey d w=k)).card * Module.finrank ℂ (qcBlock d (qcRep k))
private theorem grouped {α β : Type*} [DecidableEq β] (s : Finset α) (key : α → β) (f : α → ℕ) (g : β → ℕ) (h : ∀ a ∈ s, f a = g (key a)) : (∑ a ∈ s, f a) = ∑ b ∈ s.image key, (s.filter (fun a => key a = b)).card * g b := by
  rw [← Finset.sum_fiberwise_of_maps_to (s:=s) (t:=s.image key) (g:=key) (fun a ha => Finset.mem_image_of_mem key ha) f]
  apply Finset.sum_congr rfl; intro b _; apply Finset.sum_const_nat; intro a ha
  obtain ⟨hm,he⟩ := Finset.mem_filter.mp ha
  simpa only [he] using h a hm
attribute [local irreducible] qcWeights qcBlock
theorem qc_orbit_formula (d : Bool) (h : ∀ w ∈ qcWeights, Module.finrank ℂ (qcBlock d w) = Module.finrank ℂ (qcBlock d (qcRep (qcKey d w)))) : Module.finrank ℂ (qcSpace d) = qcOrbitTotal d := (qc_profile_sum d).trans (grouped qcWeights (qcKey d) (fun w => Module.finrank ℂ (qcBlock d w)) (fun k => Module.finrank ℂ (qcBlock d (qcRep k))) h)
end E7Su8InstantonComplex
