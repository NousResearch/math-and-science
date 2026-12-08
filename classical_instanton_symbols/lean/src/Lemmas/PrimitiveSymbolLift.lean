import Mathlib

theorem CartanClassicalInstantonSymbols.primitive_symbol_lift {A B C D P Q S : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup D] [AddCommGroup P] [AddCommGroup Q] [AddCommGroup S] (d₀ : A →+ B) (d₁ : B →+ C) (d₂ : C →+ D) (s₀ : P →+ Q) (s₁ : Q →+ S) (L₀ : P →+ B) (L₁ : Q →+ C) (L₂ : S →+ D) (hsq : ∀ α, d₂ (d₁ α) = 0) (hcomm₀ : ∀ γ, d₁ (L₀ γ) = L₁ (s₀ γ)) (hcomm₁ : ∀ β, d₂ (L₁ β) = L₂ (s₁ β)) (hinj : Function.Injective L₂) (hex : ∀ b, d₁ b = 0 → ∃ a, d₀ a = b) (hshift : ∀ β, s₁ β = 0 → ∃ γ, s₀ γ = β) {α : B} {β : Q} (h : d₁ α = L₁ β) : ∃ δ γ, α = L₀ γ + d₀ δ := by
  have hb : s₁ β = 0 := hinj (by rw [← hcomm₁, ← h, hsq, map_zero])
  obtain ⟨γ, hγ⟩ := hshift β hb
  obtain ⟨δ, hδ⟩ := hex (α - L₀ γ) (by rw [map_sub, h, hcomm₀, hγ, sub_self])
  exact ⟨δ, γ, by rw [hδ]; abel⟩
