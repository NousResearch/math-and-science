import Lemmas.QcDelTiny
namespace E7Su8InstantonComplex
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option Elab.async false
del_proof h1 122240123 3
del_proof h2 122340113 1
del_proof h3 122340122 2
del_proof h4 123330113 3
del_proof h5 112341122 11
del_proof h6 122240222 9
del_proof h7 122341112 7
del_proof h8 123330122 7
def qcDelB : List (ℕ × ℕ) := [(122240123,3),(122340113,1),(122340122,2),(123330113,3),(112341122,11),(122240222,9),(122341112,7),(123330122,7)]
theorem qc_del_b : qcAllDel qcDelB := qcConsDel h1 <| qcConsDel h2 <| qcConsDel h3 <| qcConsDel h4 <| qcConsDel h5 <| qcConsDel h6 <| qcConsDel h7 <| qcConsDel h8 <| by simp [qcAllDel]
end E7Su8InstantonComplex
