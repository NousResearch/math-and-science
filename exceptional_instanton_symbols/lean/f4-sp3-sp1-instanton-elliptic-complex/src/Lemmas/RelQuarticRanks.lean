import Lemmas.RelQuarticRankFromRows
import Lemmas.RelQuarticOwnersAll
import Lemmas.RestrictedThree
namespace F4Sp3Sp1InstantonComplex.RelQ
theorem cert_from_rows (h : ∀ i : Fin 9072, rowTest i) : ZRows.Certificate zFour 8036 := cert_from_rows_and_owners h ownersAll
/-- The same row checks give both full and all coordinate-deleted ranks, with no deletion shards. -/
theorem quartic_ranks_from_rows (h : ∀ i : Fin 9072, rowTest i) : Module.finrank ℂ C4a = 8036 ∧ ∀ i : Fin 28, Module.finrank ℂ (C4a.map (erase i)) = 7416 := by
  have d := sparse_echelon_sound (cert_from_rows h)
  have hs : C4a = ZRows.spanC zFour := z_rows_spec.2
  rw [← hs] at d
  refine ⟨d,fun i => ?_⟩
  let m := Module.finrank ℂ (C4a.map (erase i))
  let r := cRank C4a (Pi.single i 1)
  have low : 2305 ≤ r := relative_of_rows h i
  have eqn := hyperplane_rank C4a i
  have high := deletion_successor_bound i C3a C4a (le_iSup (fun x => C3a.map (cwedge x)) (Pi.single i 1))
  rw [d,restricted_three] at high
  have hhigh : m + 620 ≤ 8036 := high
  rw [d] at eqn
  have he : r + 8036 = 2925 + m := by simpa only [show Nat.choose 27 3 = 2925 by decide] using eqn
  change m = 7416
  omega
end F4Sp3Sp1InstantonComplex.RelQ
