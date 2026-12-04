import Lemmas.SLTrialInvWidth
namespace V7.SL.Trial
set_option maxRecDepth 8000
set_option maxHeartbeats 1500000
lemma modWidth {N L:ℕ} (hN:0<N) (h:N.size≤L) (x:ℕ) : (x%N).size≤L := (Nat.size_le_size (Nat.mod_lt _ hN).le).trans h
lemma subWidth {x L:ℕ} (hx:x.size≤L) (y:ℕ) : (x-y).size≤L := (Nat.size_le_size (Nat.sub_le ..)).trans hx
lemma wideProd {x y L W:ℕ} (hx:x.size≤L) (hy:y.size≤L) (hw:2*L+3≤W) : (x*y).size≤W := by have := Init.size_prod x y;omega
lemma wideSum {x y L W:ℕ} (hx:x.size≤L) (hy:y.size≤L) (hw:2*L+3≤W) : (x+y).size≤W := by have := Init.size_sum x y;omega
macro "proveMods" hn:ident h0:ident hw:ident hLW:ident : tactic => `(tactic| first | assumption | exact modWidth $hn (LE.le.trans $h0 $hLW) _ | (apply wideProd _ _ $hw <;> first | assumption | exact modWidth $hn $h0 _) | (apply wideSum _ _ $hw <;> first | assumption | exact modWidth $hn $h0 _) | (apply subWidth;apply wideSum _ _ $hw <;> first | assumption | exact modWidth $hn $h0 _) | (apply LE.le.trans _ $hLW;first | assumption | apply subWidth;assumption))
lemma startWidth (v:Mem) (L W:ℕ) (hN:0<v 0) (h0:(v 0).size≤L) (h1:(v 1).size≤L) (h3:(v 3).size≤L) (h4:(v 4).size≤L) (h5:(v 5).size≤L) (h6:(v 6).size≤L) (hL:3≤L) (hw:2*L+3≤W) : writes W start v := by
  have hw' : L≤W := by omega
  have c0 : Nat.size 0≤L := by change 0≤L;omega
  have c2 : Nat.size 2≤L := by change 2≤L;omega
  have c3 : Nat.size 3≤L := by change 2≤L;omega
  have c4 : Nat.size 4≤L := by change 3≤L;omega
  unfold start
  simp +decide only [writes,block,List.foldr,Stmt.eval,Op.val,Function.update,↓reduceDIte,and_true,mm,ms]
  repeat' apply And.intro
  all_goals proveMods hN h0 hw hw'
end V7.SL.Trial
