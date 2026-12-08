import Lemmas.Q4KernelPackedWindow
import Lemmas.Q4R9LowQ0
import Lemmas.Q4R9LowQ4
import Lemmas.Q4R9LowQ8
import Lemmas.Q4R9LowQ12
namespace E6Sp4InstantonComplex.Q4Replay
attribute [local irreducible] q4FastFineWindow Q4Fine.window q4FastFineScore
alias fullBucket1 := r9LowB1
alias fullBucket2 := r9LowB2
alias fullBucket3 := r9LowB3
alias quarter4_b0 := r9LowB4
alias quarter4_b1 := r9LowB5
alias quarter4_b2 := r9LowB6
alias quarter4_b3 := r9LowB7
alias quarter8_b0 := r9Quarter8_b0
alias quarter8_b1 := r9Quarter8_b1
alias quarter8_b2 := r9Quarter8_b2
alias quarter8_b3 := r9Quarter8_b3
alias quarter12_b0 := r9Quarter12_b0
alias quarter12_b1 := r9Quarter12_b1
alias quarter12_b2 := r9Quarter12_b2
alias quarter12_b3 := r9Quarter12_b3
alias quarter4 := r9Quarter4
alias quarter8 := r9Quarter8
alias quarter12 := r9Quarter12
theorem fullWindow0 : Q4Fine.window false 0 16 = 1333 := window_of_four (a:=0) (s:=506) (t:=460) (u:=277) (v:=90) r9Quarter0 r9Quarter4 r9Quarter8 r9Quarter12
end E6Sp4InstantonComplex.Q4Replay
