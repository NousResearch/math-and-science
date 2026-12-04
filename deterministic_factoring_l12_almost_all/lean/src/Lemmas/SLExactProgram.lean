import Lemmas.SLTrial
import Lemmas.SLSearchShared
namespace V7.SL.Ctrl.Shared
def exactProgram (D:ℕ) : V7.SL.Stmt 96 := program D Trial.trialCode
theorem exactProgramCorrect (D:ℕ) (v:Vec 96) (hN:1<v 0) : (exactProgram D).eval v 0 = V7.search D (v 0) := by
  apply programCorrect D v Trial.trialCode hN
  intro t ht;simpa only [← ht] using (Trial.trialRuns t).1
end V7.SL.Ctrl.Shared
