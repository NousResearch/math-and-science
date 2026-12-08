import Lemmas.RealBoundsData
import Lemmas.RealSplit
import Lemmas.AxisSymmetry
import Lemmas.ThreeRanks
import Lemmas.QuarticFull
import Lemmas.QuarticDeleted
namespace E8E7Sp1InstantonComplex
theorem real_bounds_dims : RealDims ∧ RealBounds := real_bounds_of_data (real_split compact_congruence) axis_symmetry ranks_three four_full four_deleted
end E8E7Sp1InstantonComplex
