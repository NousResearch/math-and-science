import Lemmas.Q4SparseG0EndD
import Lemmas.Q4SparseG0B2
import Lemmas.Q4SparseG0B4
import Lemmas.Q4SparseG0B6
namespace E6Sp4InstantonComplex.Q4Replay
namespace Lane.MG0.B0
set_option maxHeartbeats 80000000
set_option maxRecDepth 100000
private theorem hb : b.all q = true := splitAll 32 endA (splitAll 32 endB (splitAll 32 endC endD))
private theorem hz : z.all q = true := splitAll 512 front (splitAll 192 k0 (splitAll 128 k1 (splitAll 96 k2 (splitAll 64 k3 (splitAll 64 nearA (splitAll 32 a0 hb))))))
attribute [local irreducible] deletedOK bucket q4FastPackedRow xs rs d count chk MG0.check
theorem closed : deletedOK 0 := laneClose 0 xs rs d hxs hrs (by rw [← MG0.check_eq]; exact hz) hn
end Lane.MG0.B0
attribute [local irreducible] deletedOK
theorem deletedEvenG0 (i : Fin 4) : deletedOK ⟨0+2*i.val,by omega⟩ := by
  fin_cases i
  · exact Lane.MG0.B0.closed
  · exact Lane.MG0.B2.closed
  · exact Lane.MG0.B4.closed
  · exact Lane.MG0.B6.closed
end E6Sp4InstantonComplex.Q4Replay
