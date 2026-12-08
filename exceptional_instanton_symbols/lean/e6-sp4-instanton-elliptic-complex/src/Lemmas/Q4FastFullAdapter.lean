import Lemmas.Q4FastPackedRow
import Lemmas.Q4FullGroupAdapter
namespace E6Sp4InstantonComplex.Q4Replay
attribute [local irreducible] fullRank q4FastPackedRow fastRow bucket q4Weights q4Matrix ThreeEC.rank?
theorem q4Fast_packed_fun (d : Bool) : q4FastPackedRow d = fastRow d := funext (q4Fast_packed_eq d)
def Q4FastFullOK (b : Fin 64) : Prop := ThreeEC.rank? 1024 ((bucket b).map (q4FastPackedRow false)) = some (fullRank b)
theorem q4Fast_full_iff (b : Fin 64) : Q4FastFullOK b ↔ FullOK b := by simp only [Q4FastFullOK,FullOK,q4Fast_packed_fun]
theorem q4Fast_full_from_packed (h : ∀ (k : Fin 8) (i : Fin 4), Q4FastFullOK ⟨8*k.val+2*i.val,by omega⟩) : (∑ w ∈ q4Weights, (q4Matrix false w).rank) = 28638 := by
  apply full_from_groups
  exact fun k i => (q4Fast_full_iff _).mp (h k i)
end E6Sp4InstantonComplex.Q4Replay
