import Lemmas.TrFast
namespace E6Sp4InstantonComplex
set_option maxHeartbeats 96000000
set_option maxRecDepth 20000
set_option Elab.async false
private theorem h0 : ∀ i : Fin 7, ∀ j, trFast 0 ⟨0+i.val,by omega⟩ j = true := by decide +kernel
private theorem h1 : ∀ i : Fin 7, ∀ j, trFast 0 ⟨7+i.val,by omega⟩ j = true := by decide +kernel
private theorem h2 : ∀ i : Fin 7, ∀ j, trFast 0 ⟨14+i.val,by omega⟩ j = true := by decide +kernel
private theorem h3 : ∀ i : Fin 7, ∀ j, trFast 0 ⟨21+i.val,by omega⟩ j = true := by decide +kernel
private theorem h4 : ∀ i : Fin 7, ∀ j, trFast 0 ⟨28+i.val,by omega⟩ j = true := by decide +kernel
private theorem h5 : ∀ i : Fin 7, ∀ j, trFast 0 ⟨35+i.val,by omega⟩ j = true := by decide +kernel
theorem trLit0 : ∀ i j, trCheck 0 i j = true := by
  intro i j; rw [←trFast_eq]
  let r : Fin 7 := ⟨i.val%7,by omega⟩
  have he : i.val/7 < 6 := by omega
  interval_cases h : i.val/7 <;> first | convert h0 r j using 2; exact Fin.ext (by dsimp [r]; omega) | convert h1 r j using 2; exact Fin.ext (by dsimp [r]; omega) | convert h2 r j using 2; exact Fin.ext (by dsimp [r]; omega) | convert h3 r j using 2; exact Fin.ext (by dsimp [r]; omega) | convert h4 r j using 2; exact Fin.ext (by dsimp [r]; omega) | convert h5 r j using 2; exact Fin.ext (by dsimp [r]; omega)
end E6Sp4InstantonComplex
