import Lemmas.QuarticWeylFull
import Lemmas.QuarticKeySum
namespace E7Spin12Sp1InstantonComplex
attribute [local irreducible] ws
theorem quartic_orbit_factorization (d : Bool) : Module.finrank ℂ (qSpace d) = orbitTotal d := by
  refine (quartic_weight_sum d).trans (quartic_key_sum d ?_)
  intro w _; cases d
  · exact (QuarticWeyl.full_key_rank w).symm
  · exact (QuarticWeyl.deleted_key_rank w).symm
#print axioms quartic_orbit_factorization
end E7Spin12Sp1InstantonComplex
