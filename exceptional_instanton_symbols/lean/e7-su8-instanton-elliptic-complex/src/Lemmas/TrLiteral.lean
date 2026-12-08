import Lemmas.TrLitA
import Lemmas.TrLitB
import Lemmas.TrLitC
import Lemmas.TrLitD
import Lemmas.TrLitE
import Lemmas.TrLitF
import Lemmas.TrLitG
import Lemmas.TrLitH
import Lemmas.TrLitI
namespace E7Su8InstantonComplex
private theorem byPart {u : ℕ} (hn : u+7 ≤ 63) {g : Fin 63} (hl : u ≤ g.val) (hr : g.val < u+7) (H : ∀ s : Fin 7, ∀ i j, trCheck ⟨u+s.val,by omega⟩ i j = true) : ∀ i j, trCheck g i j = true := by
  let s : Fin 7 := ⟨g.val-u,by omega⟩; have h : g = (⟨u+s.val,by omega⟩ : Fin 63) := Fin.ext (by dsimp [s]; omega); exact h.symm ▸ H s
theorem trLiteral (g : Fin 63) : ∀ i j, trCheck g i j = true := by
  by_cases a : g.val < 7; · exact trLitA ⟨g.val,a⟩
  by_cases b : g.val < 14; · exact byPart (u:=7) (by decide) (by omega) b trLitB
  by_cases c : g.val < 21; · exact byPart (u:=14) (by decide) (by omega) c trLitC
  by_cases d : g.val < 28; · exact byPart (u:=21) (by decide) (by omega) d trLitD
  by_cases e : g.val < 35; · exact byPart (u:=28) (by decide) (by omega) e trLitE
  by_cases f : g.val < 42; · exact byPart (u:=35) (by decide) (by omega) f trLitF
  by_cases h : g.val < 49; · exact byPart (u:=42) (by decide) (by omega) h trLitG
  by_cases j : g.val < 56; · exact byPart (u:=49) (by decide) (by omega) j trLitH
  exact byPart (u:=56) (by decide) (by omega) g.isLt trLitI
end E7Su8InstantonComplex
