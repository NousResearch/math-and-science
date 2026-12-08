import Lemmas.Q4Deleted16Near
import Lemmas.Q4Deleted16Lower2
import Lemmas.Q4Deleted16Last
namespace E6Sp4InstantonComplex.Q4Replay
open Lane Lane.B16
set_option maxRecDepth 100000
private theorem bE : b = base := by simp only [b,a1,a,a0,base,List.drop_drop]
private theorem xE : x = tail0 := rfl
attribute [local irreducible] deletedOK bucket q4FastPackedRow xs rs d count chk Fast.check tail2 h base b x tail0 f v t
theorem deleted16 : deletedOK 16 := by
  have hh : b.all q = true := by rw [bE]; exact lower3 (lower4 (lower5 B16.last))
  have hx : x.all q = true := by rw [xE]; exact lower (lower2 hh)
  have hz : z.all q = true := front (middle (near hx))
  exact laneClose 16 xs rs d hxs hrs (by rw [← Fast.check_eq]; exact hz) hn
end E6Sp4InstantonComplex.Q4Replay
