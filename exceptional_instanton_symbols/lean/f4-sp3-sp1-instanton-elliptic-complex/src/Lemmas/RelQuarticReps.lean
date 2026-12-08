import Lemmas.RelQuarticReplay
import Lemmas.RelQuarticOrbit
import Lemmas.Hyperplane
namespace F4Sp3Sp1InstantonComplex
private theorem orbits (i : Fin 28) : cRank C4a (Pi.single i 1) = cRank C4a (Pi.single (RelQ.rep i) 1) := RelQ.orbit_reduce (fun s g a b _ => RelQ.cert s g a b) i
theorem quartic_deletion_orbits (i : Fin 28) : Module.finrank ℂ (C4a.map (erase i)) = Module.finrank ℂ (C4a.map (erase (RelQ.rep i))) := by
  have h := hyperplane_rank C4a i; have h' := hyperplane_rank C4a (RelQ.rep i); rw [orbits] at h; omega
theorem quartic_orbit_iff : (∀ i : Fin 28, 2305 ≤ cRank C4a (Pi.single i 1)) ↔ 2305 ≤ cRank C4a (Pi.single 21 1) ∧ 2305 ≤ cRank C4a (Pi.single 27 1) := by
  constructor
  · intro h; exact ⟨h 21, h 27⟩
  · intro ⟨h,h'⟩ i; rw [orbits,RelQ.rep]; split_ifs <;> assumption
end F4Sp3Sp1InstantonComplex
