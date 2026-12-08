import Lemmas.Split
import Lemmas.Two
import Lemmas.Three
import Lemmas.Orbit
import Lemmas.Torus
import Lemmas.Axis
namespace E6Sp4InstantonComplex
theorem split_lower_23 (z : CV) (hz : z ≠ 0) : 41 ≤ cRank C2a z ∧ 784 ≤ cRank C3a z := by
  obtain ⟨y,hy,e⟩ := orbit_expose z hz
  have a := congrArg Prod.fst e
  have b := congrArg (fun p : ℕ × ℕ × ℕ => p.2.1) e
  simp only [RankTriple] at a b
  obtain ⟨u,v,_⟩ := torus_specialize y hy
  have s := axis_formula C2a
  have t := axis_formula C3a
  rw [two_ranks.1,two_ranks.2] at s
  rw [three_ranks.1,three_ranks.2] at t
  norm_num [Nat.choose] at s t
  omega
end E6Sp4InstantonComplex
