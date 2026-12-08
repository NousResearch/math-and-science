import Lemmas.CIIKoszulGrading
import Lemmas.PrimitiveSymbolLift
namespace CartanClassicalInstantonSymbols
/-! Lift a relation dα=Lβ through the two coefficient diagonals. In degree one
the support condition on γ is exterior degree −1, hence forces γ = 0. -/
theorem ciiK_primitive_exact {q k : ℕ} (j : Fin q) (hk : k < q) (hk₁ : 0 < k) {a b : CiiKArray q} (ha : a ∈ ciiKSpace q k k) (hb : b ∈ ciiKSpace q ((k:ℤ)+1) ((k:ℤ)-1)) (h : ciiKD j a = ciiKL b) : ∃ δ ∈ ciiKSpace q ((k:ℤ)-1) ((k:ℤ)-1), ∃ γ ∈ ciiKSpace q k ((k:ℤ)-2), a = ciiKL γ + ciiKD j δ := by
  let t : ℤ := k
  let d₀ := ciiKDmap j (t-1) (t-1) t t
  let d₁ := ciiKDmap j t t (t+1) (t+1)
  let d₂ := ciiKDmap j (t+1) (t+1) (t+2) (t+2)
  let s₀ := ciiKDmap j t (t-2) (t+1) (t-1)
  let s₁ := ciiKDmap j (t+1) (t-1) (t+2) t
  let L₀ := ciiKLmap (q:=q) t (t-2) t t
  let L₁ := ciiKLmap (q:=q) (t+1) (t-1) (t+1) (t+1)
  let L₂ := ciiKLmap (q:=q) (t+2) t (t+2) (t+2)
  have mainEx (v : ciiKSpace q t t) (hv : d₁ v = 0) : ∃ u, d₀ u = v := by
    obtain ⟨u,hu,huv⟩ := ciiK_syzygy j (show 0<t by dsimp [t]; exact_mod_cast hk₁) v.property (congrArg Subtype.val hv)
    exact ⟨⟨u,hu⟩,Subtype.ext huv⟩
  have shiftEx (v : ciiKSpace q (t+1) (t-1)) (hv : s₁ v = 0) : ∃ u, s₀ u = v := by
    obtain ⟨u,hu,huv⟩ := ciiK_syzygy j (show 0<t+1 by dsimp [t]; omega) v.property (congrArg Subtype.val hv)
    have he : t-1-1 = t-2 := by omega
    simp only [add_sub_cancel_right,he] at hu
    exact ⟨⟨u,hu⟩,Subtype.ext huv⟩
  have hL : Function.Injective L₂ := ciiKLmap_inj hk _ _ _
  obtain ⟨δ,γ,H⟩ := primitive_symbol_lift d₀ d₁ d₂ s₀ s₁ L₀ L₁ L₂ (fun v => Subtype.ext (ciiKD_sq j v.val)) (fun v => Subtype.ext (ciiKD_comm j v.val)) (fun v => Subtype.ext (ciiKD_comm j v.val)) hL mainEx shiftEx (α:=⟨a,ha⟩) (β:=⟨b,hb⟩) (Subtype.ext h)
  exact ⟨δ.val,δ.property,γ.val,γ.property,congrArg Subtype.val H⟩
end CartanClassicalInstantonSymbols
