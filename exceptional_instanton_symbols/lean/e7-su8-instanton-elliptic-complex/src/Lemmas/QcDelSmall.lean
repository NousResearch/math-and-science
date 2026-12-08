import Lemmas.QcDelTiny
namespace E7Su8InstantonComplex
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option Elab.async false
del_proof h1 111330233 4
del_proof h2 111340223 1
del_proof h3 111341123 4
del_proof h4 112240133 1
def qcDelSmall : List (ℕ × ℕ) := [(111330233,4),(111340223,1),(111341123,4),(112240133,1)]
theorem qc_del_small : qcAllDel qcDelSmall := qcConsDel h1 <| qcConsDel h2 <| qcConsDel h3 <| qcConsDel h4 <| by simp [qcAllDel]
end E7Su8InstantonComplex
