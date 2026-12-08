import Lemmas.QuarticOrbits
namespace E7Spin12Sp1InstantonComplex
private theorem grouped {α β : Type*} [DecidableEq β] (s : Finset α) (key : α → β) (f : α → ℕ) (g : β → ℕ) (h : ∀ a ∈ s, f a = g (key a)) : (∑ a ∈ s, f a) = ∑ b ∈ s.image key, (s.filter (fun a => key a = b)).card * g b := by
  rw [← Finset.sum_fiberwise_of_maps_to (s:=s) (t:=s.image key) (g:=key) (fun a ha => Finset.mem_image_of_mem key ha) f]
  apply Finset.sum_congr rfl; intro b _; apply Finset.sum_const_nat; intro a ha
  obtain ⟨hm,he⟩ := Finset.mem_filter.mp ha
  simpa only [he] using h a hm
theorem quartic_key_sum (d : Bool) (h : ∀ w ∈ ws, Module.finrank ℂ (qBlock d w) = Module.finrank ℂ (qBlock d (repWt d (qKey d w)))) : (∑ w ∈ ws, Module.finrank ℂ (qBlock d w)) = orbitTotal d := grouped ws (qKey d) (fun w => Module.finrank ℂ (qBlock d w)) (fun k => Module.finrank ℂ (qBlock d (repWt d k))) h
end E7Spin12Sp1InstantonComplex
