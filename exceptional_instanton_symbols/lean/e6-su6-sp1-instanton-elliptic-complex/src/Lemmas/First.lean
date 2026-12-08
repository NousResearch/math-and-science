import Lemmas.Frozen
namespace E6Su6Sp1InstantonComplex
theorem d0_injective (x : V) (hx : x ≠ 0) : LinearMap.ker (d0 x) = ⊥ := by
  classical
  apply le_antisymm _ bot_le
  intro a ha
  rw [Submodule.mem_bot]
  obtain ⟨i, hi⟩ : ∃ i : Fin 40, x i ≠ 0 := by
    by_contra! h
    exact hx (by ext i; exact h i)
  let t : IncTuple 1 := ⟨fun _ => i, fun j k hjk => (by omega : False).elim⟩
  have hz : (d0 x a) t = 0 := by rw [LinearMap.mem_ker.mp ha]; rfl
  have hz' : x i * a ⟨t.1 ∘ (0 : Fin 1).succAbove, t.2.comp (Fin.strictMono_succAbove 0)⟩ = 0 := by simpa [d0, wedge1, t] using hz
  have h := (mul_eq_zero.mp hz').resolve_left hi
  ext s
  have he : s = (⟨t.1 ∘ (0 : Fin 1).succAbove, t.2.comp (Fin.strictMono_succAbove 0)⟩ : IncTuple 0) := by apply Subtype.ext; funext j; exact Fin.elim0 j
  change a s = 0
  rw [he]; exact h
end E6Su6Sp1InstantonComplex
