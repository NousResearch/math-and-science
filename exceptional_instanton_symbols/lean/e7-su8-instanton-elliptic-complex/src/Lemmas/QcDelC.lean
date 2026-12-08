import Lemmas.QcDelTiny
namespace E7Su8InstantonComplex
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option Elab.async false
del_proof h1 111131333 15
del_proof h2 111142223 12
del_proof h3 111241223 12
del_proof h4 111331133 15
del_proof h5 111341222 12
del_proof h6 112220333 12
del_proof h7 112230233 12
del_proof h8 112241123 12
def qcDelC : List (ℕ × ℕ) := [(111131333,15),(111142223,12),(111241223,12),(111331133,15),(111341222,12),(112220333,12),(112230233,12),(112241123,12)]
theorem qc_del_c : qcAllDel qcDelC := qcConsDel h1 <| qcConsDel h2 <| qcConsDel h3 <| qcConsDel h4 <| qcConsDel h5 <| qcConsDel h6 <| qcConsDel h7 <| qcConsDel h8 <| by simp [qcAllDel]
end E7Su8InstantonComplex
