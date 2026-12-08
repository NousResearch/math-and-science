import Lemmas.TrLitA
import Lemmas.TrLitB
import Lemmas.TrLitC
import Lemmas.TrLitD
import Lemmas.TrLitE
import Lemmas.TrLitF
import Lemmas.TrLitG
import Lemmas.TrLitH
import Lemmas.TrLitI
namespace E6Sp4InstantonComplex
attribute [local irreducible] trCheck
private theorem byBlock (q : Fin 9) (r : Fin 4) : ∀ i j, trCheck ⟨4*q.val+r.val,by omega⟩ i j = true := by
  fin_cases q
  · have h : (⟨0+r.val,by omega⟩ : Fin 36) = Fin.castAdd 32 r := Fin.ext (by change 0+r.val=r.val; omega)
    exact h.symm ▸ trLitA r
  · exact trLitB r
  · exact trLitC r
  · exact trLitD r
  · exact trLitE r
  · exact trLitF r
  · exact trLitG r
  · exact trLitH r
  · exact trLitI r
theorem trLiteral : ∀ g i j, trCheck g i j = true := by
  intro g
  let r : Fin 4 := ⟨g.val%4,by omega⟩
  let q : Fin 9 := ⟨g.val/4,by omega⟩
  have he : g = (⟨4*q.val+r.val,by omega⟩ : Fin 36) := Fin.ext (by dsimp [q,r]; omega)
  exact he ▸ byBlock q r
end E6Sp4InstantonComplex
