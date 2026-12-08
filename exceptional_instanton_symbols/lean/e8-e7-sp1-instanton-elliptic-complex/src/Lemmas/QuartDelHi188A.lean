import Lemmas.QuartDelHi160A
namespace E8E7Sp1InstantonComplex.Replay.QuartNum.LowDel
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
set_option Elab.async false
private def w := 13415815264586
private def c : WCert := eval% mkF w 188 509
private theorem h0 : depAt w c 0 = true := by decide +kernel
private theorem h1 : depAt w c 1 = true := by decide +kernel
private theorem h2 : depAt w c 2 = true := by decide +kernel
private theorem h3 : depAt w c 3 = true := by decide +kernel
private theorem h4 : depAt w c 4 = true := by decide +kernel
private theorem h5 : depAt w c 5 = true := by decide +kernel
private theorem h6 : depAt w c 6 = true := by decide +kernel
private theorem h7 : depAt w c 7 = true := by decide +kernel
private theorem h8 : depAt w c 8 = true := by decide +kernel
attribute [local irreducible] depAt
theorem high188a : valid true (13415815264586,188) := by
  apply splitF (m:=9) (c:=c) (p:=509) (by decide +kernel) (by decide +kernel) _ (by decide +kernel)
  intro i; fin_cases i <;> first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact h6 | exact h7 | exact h8
end E8E7Sp1InstantonComplex.Replay.QuartNum.LowDel
