import Lemmas.SLTrialStartWidth
namespace V7.SL.Trial
set_option maxRecDepth 8000
set_option maxHeartbeats 6000000
lemma chordWidth (v:Mem) (L W:ℕ) (hN:0<v 0) (h0:(v 0).size≤L) (_h4:(v 4).size≤L) (_h21:(v 21).size≤L) (h22:(v 22).size≤L) (h24:(v 24).size≤L) (_h25:(v 25).size≤L) (h49:(v 49).size≤L) (hw:2*L+3≤W) : writes W chordCode v := by
  have hw' : L≤W := by omega
  unfold chordCode
  simp +decide only [writes,block,List.foldr,Stmt.eval,Op.val,Function.update,↓reduceDIte,and_true,mm,ms]
  repeat' apply And.intro
  all_goals proveMods hN h0 hw hw'
end V7.SL.Trial
