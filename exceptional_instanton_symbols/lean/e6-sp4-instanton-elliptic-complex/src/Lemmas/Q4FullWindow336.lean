import Lemmas.Q4FastFullChunks
namespace E6Sp4InstantonComplex.Q4Replay
set_option maxRecDepth 100000
set_option maxHeartbeats 80000000
set_option Elab.async false
private theorem h : q4FastFineWindow false 336 16 = 516 := by decide +kernel
attribute [local irreducible] Q4Fine.window q4FastFineWindow
theorem fullWindow336 : Q4Fine.window false 336 16 = 516 := (congrFun (congrFun (q4Fast_fine_window_eq false) 336) 16).symm.trans h
end E6Sp4InstantonComplex.Q4Replay
