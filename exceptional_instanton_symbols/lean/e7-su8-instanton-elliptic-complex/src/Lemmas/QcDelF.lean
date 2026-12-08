import Lemmas.QcDelTiny
namespace E7Su8InstantonComplex
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
set_option Elab.async false
del_proof h1 111331223 44
del_proof h2 112231133 44
del_proof h3 112241222 33
del_proof h4 112331123 43
def qcDelF : List (ℕ × ℕ) := [(111331223,44),(112231133,44),(112241222,33),(112331123,43)]
theorem qc_del_f : qcAllDel qcDelF := qcConsDel h1 <| qcConsDel h2 <| qcConsDel h3 <| qcConsDel h4 <| by simp [qcAllDel]
end E7Su8InstantonComplex
