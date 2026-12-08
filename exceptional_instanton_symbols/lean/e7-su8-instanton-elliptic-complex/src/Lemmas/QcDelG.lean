import Lemmas.QcDelTiny
namespace E7Su8InstantonComplex
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
set_option Elab.async false
del_proof h1 113331122 39
del_proof h2 122220233 34
del_proof h3 122230223 33
del_proof h4 122330222 29
del_proof h5 122331113 39
def qcDelG : List (ℕ × ℕ) := [(113331122,39),(122220233,34),(122230223,33),(122330222,29),(122331113,39)]
theorem qc_del_g : qcAllDel qcDelG := qcConsDel h1 <| qcConsDel h2 <| qcConsDel h3 <| qcConsDel h4 <| qcConsDel h5 <| by simp [qcAllDel]
end E7Su8InstantonComplex
