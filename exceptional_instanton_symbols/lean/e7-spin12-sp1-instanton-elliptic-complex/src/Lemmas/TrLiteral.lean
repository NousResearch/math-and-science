import Lemmas.TrFa
import Lemmas.TrFb
import Lemmas.TrFc
import Lemmas.TrFd
import Lemmas.TrFe
import Lemmas.TrFf
import Lemmas.TrFg
import Lemmas.TrFh
import Lemmas.TrFi
import Lemmas.TrFj
import Lemmas.TrFk
import Lemmas.TrFl
namespace E7Spin12Sp1InstantonComplex
private theorem byPart {u n : ℕ} (hn : u+n ≤ 69) {g : Fin 69} (hl : u ≤ g.val) (hr : g.val < u+n) (H : ∀ s : Fin n, ∀ i j, trCheck ⟨u+s.val,by omega⟩ i j = true) : ∀ i j, trCheck g i j = true := by
  let s : Fin n := ⟨g.val-u,by omega⟩; have h : g = (⟨u+s.val,by omega⟩ : Fin 69) := Fin.ext (by dsimp [s]; omega); exact h.symm ▸ H s
theorem trLiteral (g : Fin 69) : ∀ i j, trCheck g i j = true := by
  by_cases a : g.val < 6; · exact trFa ⟨g.val,a⟩
  by_cases b : g.val < 12; · exact byPart (u:=6) (n:=6) (by decide) (by omega) b trFb
  by_cases c : g.val < 18; · exact byPart (u:=12) (n:=6) (by decide) (by omega) c trFc
  by_cases d : g.val < 24; · exact byPart (u:=18) (n:=6) (by decide) (by omega) d trFd
  by_cases e : g.val < 30; · exact byPart (u:=24) (n:=6) (by decide) (by omega) e trFe
  by_cases f : g.val < 36; · exact byPart (u:=30) (n:=6) (by decide) (by omega) f trFf
  by_cases h : g.val < 42; · exact byPart (u:=36) (n:=6) (by decide) (by omega) h trFg
  by_cases j : g.val < 48; · exact byPart (u:=42) (n:=6) (by decide) (by omega) j trFh
  by_cases k : g.val < 54; · exact byPart (u:=48) (n:=6) (by decide) (by omega) k trFi
  by_cases l : g.val < 60; · exact byPart (u:=54) (n:=6) (by decide) (by omega) l trFj
  by_cases m : g.val < 66; · exact byPart (u:=60) (n:=6) (by decide) (by omega) m trFk
  exact byPart (u:=66) (n:=3) (by decide) (by omega) g.isLt trFl
end E7Spin12Sp1InstantonComplex
