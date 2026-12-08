import Lemmas.Q4FineWindow
import Lemmas.Q4FastFullAdapter
namespace E6Sp4InstantonComplex.Q4Replay
open Q4Fine (calcRank score window)
set_option Elab.async false
def q4FastFineScore (d : Bool) (k : ℕ) : ℕ := (ThreeEC.rank? 1024 ((Q4Fine.bucket (Fin.ofNat 512 k)).map (q4FastPackedRow d))).getD 100000
def q4FastFineWindow (d : Bool) (a l : ℕ) : ℕ := ((List.range' a l).map (q4FastFineScore d)).sum
attribute [local irreducible] q4FastPackedRow fastRow Q4Fine.bucket ThreeEC.rank? q4Weights q4Matrix
theorem q4Fast_fine_score_eq (d : Bool) : q4FastFineScore d = score d := by
  funext k
  simp only [q4FastFineScore,score,calcRank,q4Fast_packed_fun]
theorem q4Fast_fine_window_eq (d : Bool) : q4FastFineWindow d = window d := by
  funext a l
  simp only [q4FastFineWindow,window,q4Fast_fine_score_eq]
theorem q4Fast_total_of_window (d : Bool) (n : ℕ) (hn : n < 100000) (hw : q4FastFineWindow d 0 512 = n) : (∑ w ∈ q4Weights, (q4Matrix d w).rank) = n :=
  Q4Fine.total_of_window d n hn (by rwa [←q4Fast_fine_window_eq d])
end E6Sp4InstantonComplex.Q4Replay
