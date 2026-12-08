import Mathlib

theorem CartanClassicalInstantonSymbols.bdi_minor_pivot {J : Type*} (a b c d : J → ℝ) (hn : ∃ t, a t ≠ 0 ∨ b t ≠ 0) (hreal : ∀ i j, a i*c j-a j*c i = b i*d j-b j*d i) (himag : ∀ i j, a i*d j-a j*d i + (b i*c j-b j*c i) = 0) : ∃ u v : ℝ, (∀ i, c i = u*a i-v*b i) ∧ (∀ i, d i = u*b i+v*a i) := by
  obtain ⟨t, ht⟩ := hn
  have hD : a t ^ 2 + b t ^ 2 ≠ 0 := by
    rcases ht with ha | hb
    · positivity
    · positivity
  refine ⟨(a t*c t+b t*d t)/(a t^2+b t^2), (a t*d t-b t*c t)/(a t^2+b t^2), ?_, ?_⟩
  · intro i
    field_simp [hD]
    linear_combination a t * hreal t i + b t * himag t i
  · intro i
    field_simp [hD]
    linear_combination -(b t) * hreal t i + a t * himag t i
