import Lemmas.StackTapeInput
namespace V7.StackTM
open AlmostAllDetFactorL12
theorem cfg_ext {M : MultiTapeTM} {a b : Config M} (hs : a.state=b.state) (ht : a.tapes=b.tapes) (hh : a.heads=b.heads) : a=b := by cases a; cases b; congr
theorem inputExact (P : StackProg) (N : ℕ) : (compiled P).initConfig N = compileCfg P (lSnap P [] N.bits) := by
  apply cfg_ext
  · apply Fin.ext; exact (label_start _).symm
  · funext i; refine Fin.cases ?_ (fun j => ?_) i
    · simpa [MultiTapeTM.initConfig,compileCfg,enc,lSnap,duo,loc] using init_word N
    · change (if j.succ.val=0 then initTape0 N else fun _ => .blank) = ((lSnap P [] N.bits).ws j).T
      by_cases hj : j = zeroW P <;> simp [lSnap,duo,loc,word,hj]
  · funext i; refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · change 0=((lSnap P [] N.bits).ws j).h
      by_cases hj : j = zeroW P <;> simp [lSnap,duo,loc,hj]
abbrev emitSnap (P : StackProg) (a : List Bool) (w : Lane) (ws : Fin P.k → Lane) := duo P .emit ⟨a.length,word 0 a⟩ w ws
theorem emitSweep (P : StackProg) (a bs : List Bool) (w : Lane) (ws : Fin P.k → Lane) (h : ∀ n : ℕ, w.T (w.h+n)=(bs[n]?.map sym).getD .blank) : ∃ c, advances (go (table P)) (bs.length+1) (emitSnap P a w ws) c ∧ c.st=.stop ∧ c.io.T=word 0 (a++bs) := by
  induction bs generalizing a w with
  | nil =>
    have hb : w.T w.h = .blank := by simpa using h 0
    refine ⟨duo P .stop (work ⟨a.length,word 0 a⟩ (.write .blank .S)) w ws,⟨_,?_,rfl⟩,rfl,?_⟩
    · simp [go,table,duo,emitSnap,hb]
    · change Function.update (word 0 a) (a.length:ℤ) .blank = word 0 (a++[])
      funext z; by_cases hz : z=(a.length:ℤ)
      · subst z; simp; simpa using (word_at 0 a a.length).symm
      · simp [Function.update_of_ne hz]
  | cons b bs ih =>
    have hb : w.T w.h = sym b := by simpa using h 0
    have e := duo_step P .emit .emit ⟨a.length,word 0 a⟩ w ws (.write (sym b) .R) (.pass .R) (by simp [table,duo,hb])
    have hh : ∀ n : ℕ, (work w (.pass .R)).T ((work w (.pass .R)).h+n) = (bs[n]?.map sym).getD .blank := by
      intro n; simpa [work,Dir.delta,Int.add_assoc,Int.add_comm 1] using h (n+1)
    obtain ⟨c,hc,hs,ht⟩ := ih (a++[b]) (work w (.pass .R)) hh
    refine ⟨c,⟨_,?_,hc⟩,hs,by simpa using ht⟩
    simpa [emitSnap,work,Dir.delta,snoc0] using e
theorem outputRun (P : StackProg) (H) (d : Fin P.q × Store P) (hd : stackStep P d = none) : ∃ c, advances (go (table P)) ((d.2 (zeroW P)).length+2) (runSnap P emptyLane H d) c ∧ c.st=.stop ∧ c.io.T=word 0 (d.2 (zeroW P)) := by
  have halt : P.op d.1 = .halt := by
    cases e : P.op d.1 with
    | halt => rfl
    | push i b n => simp [stackStep,e] at hd
    | peek i x y z => simp [stackStep,e] at hd
    | pop i x y z => cases v : d.2 i <;> simp [stackStep,e,v] at hd
  let ws := fun i => loc (H i) (d.2 i)
  obtain ⟨c,hc,hs,ht⟩ := emitSweep P [] (d.2 (zeroW P)) (ws (zeroW P)) ws (fun n => word_at _ _ n)
  refine ⟨c,⟨_,?_,hc⟩,hs,by simpa using ht⟩
  simp [go,runSnap,table,halt,emitSnap,duo,ws,emptyLane,loc]
end V7.StackTM
