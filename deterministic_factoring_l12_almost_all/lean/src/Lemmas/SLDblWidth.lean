import Lemmas.SLTrialStartWidth
namespace V7.SL.Trial
set_option maxRecDepth 8000
set_option maxHeartbeats 6000000
lemma dblWidth (v:Mem) (L W:ℕ) (hN:0<v 0) (h0:(v 0).size≤L) (h4:(v 4).size≤L) (h20:(v 20).size≤L) (h24:(v 24).size≤L) (_h25:(v 25).size≤L) (h49:(v 49).size≤L) (hL:2≤L) (hw:2*L+3≤W) : writes W dblCode v := by
  have hw' : L≤W := by omega
  have c2 : Nat.size 2≤L := hL
  have c3 : Nat.size 3≤L := hL
  unfold dblCode
  simp +decide only [writes,block,List.foldr,Stmt.eval,Op.val,Function.update,↓reduceDIte,and_true,mm,ma,ms]
  repeat' apply And.intro
  all_goals proveMods hN h0 hw hw'
end V7.SL.Trial
