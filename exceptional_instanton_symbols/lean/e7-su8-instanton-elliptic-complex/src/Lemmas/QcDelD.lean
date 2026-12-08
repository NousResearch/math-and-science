import Lemmas.QcDelTiny
namespace E7Su8InstantonComplex
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option Elab.async false
del_proof h1 112330223 12
del_proof h2 113330222 12
del_proof h3 113331113 14
del_proof h4 122230133 12
del_proof h5 122241113 12
del_proof h6 122330123 11
del_proof h7 123331112 23
def qcDelD : List (ℕ × ℕ) := [(112330223,12),(113330222,12),(113331113,14),(122230133,12),(122241113,12),(122330123,11),(123331112,23)]
theorem qc_del_d : qcAllDel qcDelD := qcConsDel h1 <| qcConsDel h2 <| qcConsDel h3 <| qcConsDel h4 <| qcConsDel h5 <| qcConsDel h6 <| qcConsDel h7 <| by simp [qcAllDel]
end E7Su8InstantonComplex
