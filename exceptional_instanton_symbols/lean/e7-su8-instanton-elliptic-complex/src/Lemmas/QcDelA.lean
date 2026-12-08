import Lemmas.QcDelTiny
namespace E7Su8InstantonComplex
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option Elab.async false
del_proof h1 112240223 3
del_proof h2 112330133 4
del_proof h3 112340123 1
del_proof h4 112340222 3
del_proof h5 112341113 4
del_proof h6 113330123 4
del_proof h7 113340122 1
del_proof h8 113341112 3
def qcDelA : List (ℕ × ℕ) := [(112240223,3),(112330133,4),(112340123,1),(112340222,3),(112341113,4),(113330123,4),(113340122,1),(113341112,3)]
theorem qc_del_a : qcAllDel qcDelA := qcConsDel h1 <| qcConsDel h2 <| qcConsDel h3 <| qcConsDel h4 <| qcConsDel h5 <| qcConsDel h6 <| qcConsDel h7 <| qcConsDel h8 <| by simp [qcAllDel]
end E7Su8InstantonComplex
