import Lemmas.Q4FullWindow336
import Lemmas.Q4FullWindow384
import Lemmas.Q4FullWindow480
namespace E6Sp4InstantonComplex.Q4Replay
attribute [local irreducible] Q4Fine.window
theorem fullWindowsA : Q4Fine.window false 336 16 = 516 ∧ Q4Fine.window false 384 16 = 523 ∧ Q4Fine.window false 480 16 = 522 := ⟨fullWindow336,fullWindow384,fullWindow480⟩
end E6Sp4InstantonComplex.Q4Replay
