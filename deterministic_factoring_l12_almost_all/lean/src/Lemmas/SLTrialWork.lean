import Lemmas.SLTrialLoops
namespace V7.SL.Trial
set_option maxRecDepth 8000
set_option maxHeartbeats 500000
private lemma four (b:R→ℕ) (p q r s:Cmd) (v:Mem) (hp:valid b p v) (hq:valid b q (p.eval v)) (hr:valid b r (q.eval (p.eval v))) (hs:∀ w,valid b s w) : valid b (block [p,q,r,s]) v := ⟨hp,hq,hr,hs _,True.intro⟩
lemma validTrial (v:Mem) : valid (loopCaps (v 0) (v 1) (v 2)) trialCode v := by
  let b := loopCaps (v 0) (v 1) (v 2)
  let t := preCode.eval (start.eval v)
  have t0 : t 0=v 0 := by dsimp only [t];keepCells
  have t2 : t 2=v 2 := by dsimp only [t];keepCells
  have t8 : t 8=3 := by dsimp only [t];rw [avoidsFrame preCode (by decide)];unfold start;trialCalc
  have t9 : t 9=v 1-2 := by dsimp only [t];rw [avoidsFrame preCode (by decide)];unfold start;trialCalc
  unfold trialCode;apply four
  · exact flatOK b start (by decide) v
  · apply checksOK b [14,15,16,17];rw [avoidsFrame start (i:=0) (by decide)];exact le_rfl
  · exact rowsOK _ _ _ t t0 t2 t8 t9
  · exact flatOK _ _ (by decide)
lemma capPoly (N U n:ℕ) : capacity (loopCaps N U n) trialCode ≤ 1000*(U+1)*(n+3)*((U+3).size+1)*(N.size+1) := by
  simp +decide only [capacity,loopCaps,trialCode,start,preCode,checkList,List.map_cons,List.map_nil,block,List.foldr,checkOne,invCode,invLoop,invInit,invOut,pairCode,eStep,rowTick,rowCode,rowPrep,scalar,scalarInit,bitTick,bitPrep,curveCode,curveRest,chordGuard,dblInv,chordInv,dblArg,chordArg,dblCode,chordCode,mm,ma,ms,↓reduceIte]
  ring_nf;omega
theorem trialWork (v:Mem) : work trialCode v ≤ 1000*(v 1+1)*(v 2+3)*((v 1+3).size+1)*((v 0).size+1) := (workCap _ _ _ (validTrial v)).trans (capPoly ..)
end V7.SL.Trial
