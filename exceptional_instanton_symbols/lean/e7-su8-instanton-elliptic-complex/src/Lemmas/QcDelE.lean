import Lemmas.QcDelTiny
namespace E7Su8InstantonComplex
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
set_option Elab.async false
del_proof h1 111132233 44
del_proof h2 111221333 44
del_proof h3 111231233 44
del_proof h4 111242222 34
def qcDelE : List (ℕ × ℕ) := [(111132233,44),(111221333,44),(111231233,44),(111242222,34)]
theorem qc_del_e : qcAllDel qcDelE := qcConsDel h1 <| qcConsDel h2 <| qcConsDel h3 <| qcConsDel h4 <| by simp [qcAllDel]
end E7Su8InstantonComplex
