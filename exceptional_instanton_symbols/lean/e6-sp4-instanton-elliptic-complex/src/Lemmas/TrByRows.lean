import Lemmas.TrFast
namespace E6Sp4InstantonComplex
def trIx (b : Fin 6) (r : Fin 7) : Fin 42 := ⟨7*b.val+r.val,by omega⟩
theorem trByRows (g : Fin 36) (hc : ∀ (b : Fin 6) (r : Fin 7) j, trFast g (trIx b r) j = true) : ∀ i j, trCheck g i j = true := by
  intro i j; rw [←trFast_eq]
  let q : Fin 6 := ⟨i.val/7,by omega⟩; let r : Fin 7 := ⟨i.val%7,by omega⟩
  have he : i = trIx q r := Fin.ext (by dsimp [trIx,q,r]; omega)
  exact he ▸ hc q r j
end E6Sp4InstantonComplex
