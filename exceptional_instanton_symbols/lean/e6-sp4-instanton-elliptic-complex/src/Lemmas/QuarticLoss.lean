import Lemmas.RealConsequences
import Lemmas.Forward
namespace E6Sp4InstantonComplex
theorem forward_of_quartic_loss (h : Module.finrank ℂ C4a ≤ Module.finrank ℂ (C4a.map erase) + 1434) : Forward := by
  apply forward_of_bounds ⟨proved_dims.2.1,proved_dims.2.2.2⟩
  intro x hx
  obtain ⟨_,_,a,b⟩ := exact_through_two x hx
  refine ⟨a.ge,b.ge,?_⟩
  obtain ⟨z,hz,_,_,rz⟩ := split_transport.2 x hx
  obtain ⟨y,hy,eq⟩ := orbit_expose z hz
  have e := congrArg (fun p : ℕ × ℕ × ℕ => p.2.2) eq
  change cRank C4a y = cRank C4a z at e
  have s := axis_formula C4a
  have m := (torus_specialize y hy).2.2
  norm_num [Nat.choose] at s
  omega
end E6Sp4InstantonComplex
