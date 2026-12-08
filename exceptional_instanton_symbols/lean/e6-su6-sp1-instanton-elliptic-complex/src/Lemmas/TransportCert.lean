import Lemmas.TransportCertA
import Lemmas.TransportCertB
import Lemmas.TransportCertC
import Lemmas.TransportCertD
namespace E6Su6Sp1InstantonComplex
theorem trAllOK (g : Fin 38) : ∀ i j, trOK g i j = true := by
  by_cases h : g.val < 10
  · exact trOKA ⟨g.val,h⟩
  by_cases h' : g.val < 20
  · let n : Fin 10 := ⟨g.val - 10,by omega⟩
    have he : g = (⟨10+n.val,by omega⟩ : Fin 38) := Fin.ext (by dsimp [n]; omega)
    exact he.symm ▸ trOKB n
  by_cases h'' : g.val < 30
  · let n : Fin 10 := ⟨g.val - 20,by omega⟩
    have he : g = (⟨20+n.val,by omega⟩ : Fin 38) := Fin.ext (by dsimp [n]; omega)
    exact he.symm ▸ trOKC n
  let n : Fin 8 := ⟨g.val - 30,by omega⟩
  have he : g = (⟨30+n.val,by omega⟩ : Fin 38) := Fin.ext (by dsimp [n]; omega)
  exact he.symm ▸ trOKD n
end E6Su6Sp1InstantonComplex
