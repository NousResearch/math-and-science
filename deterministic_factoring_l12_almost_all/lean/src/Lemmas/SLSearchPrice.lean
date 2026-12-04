import Lemmas.SLSearchPriceTrials
namespace V7.SL.Ctrl.Price
lemma preLive (N U n : ℕ) (v : Mem) (a : v 0=N) (b : v 1=U) (c : v 2=n) (d : v 65=n^6) : Live (policy N U n) 73 (prepare.eval v) := by
  intro i lo hi
  have h : i.val=64 ∨ i.val=65 ∨ i.val=66 ∨ i.val=67 ∨ i.val=68 ∨ i.val=69 ∨ i.val=70 ∨ i.val=71 ∨ i.val=72 := by omega
  rcases h with h|h|h|h|h|h|h|h|h
  all_goals first | (have e : i=64 := Fin.ext h;subst i) | (have e : i=65 := Fin.ext h;subst i) | (have e : i=66 := Fin.ext h;subst i) | (have e : i=67 := Fin.ext h;subst i) | (have e : i=68 := Fin.ext h;subst i) | (have e : i=69 := Fin.ext h;subst i) | (have e : i=70 := Fin.ext h;subst i) | (have e : i=71 := Fin.ext h;subst i) | (have e : i=72 := Fin.ext h;subst i)
  all_goals simp +decide [policy,prepare,seqAt,setAt,litAt,cp,Op.val,a,b,c,d] <;> omega
lemma divBound {W U} (wu : U.size+3 ≤ W) (v : Mem) (fv : Fit W v) (hr : v 69≤U) : Fit W (divs.eval v) ∧ Agree 73 (divs.eval v) v ∧ cost divs v ≤ (U+1)*(15*C W) := by
  let A (i : Reg) (x : ℕ) := if i=69 then x≤U else True
  have b : Budget A W 74 divisStep (10*C W) := by
    intro w _ f
    have hb := safeSmall divisStep (W:=W) (by simp +decide [divisStep,Small,cp];omega) w f
    exact ⟨hb.1,frEval divisStep (by simp +decide [divisStep,Fr,cp]) w,hb.2.trans (Nat.mul_le_mul_right _ (by decide))⟩
  have main := scanBound 73 69 (by decide) (by decide) (by decide) (by decide) ((plusWidth U).trans wu) (by omega) (A:=A) (fun w h => by simpa [A] using h 69 (by decide) (by decide)) (by intro i hi;change (if (73:Reg)=69 then _ else True);simp +decide) b
  obtain ⟨f,fr,k⟩ := main v (by intro i a b;by_cases e : i=69 <;> simp [A,e,hr]) fv
  exact ⟨f,fr,by simpa only [divs,←Nat.add_mul,show (10:ℕ)+5=15 from rfl] using k⟩
def visits (n U : ℕ) := (n+1)*(n^6+1)^2*(U+1)^2
theorem programBound {D N W T} (p : V7.SL.Stmt 64) (hN : 0<N) (H : Init.width D N ≤ W) (tr : Contract N (V7.cutoff D N) N.size W T p) : V7.SL.price (Shared.program D p) (input N) ≤ visits N.size (V7.cutoff D N)*(T+200*C W) := by
  let n := N.size
  let U := V7.cutoff D N
  let v := (Init.initProg D).eval (input N)
  let e := prepare.eval v
  let q := divs.eval e
  let trial := liftTrial (Shared.read p)
  let z := (trialPhase trial).eval q
  change (D+8)*(n+1) ≤ W at H
  have hn : n+3 ≤ W := by nlinarith only [H,Nat.zero_le (D*n),Nat.zero_le D,Nat.zero_le n]
  have hu : U.size ≤ D*n+1 := Init.cutoffWidth D N
  have wu : U.size+3 ≤ W := by nlinarith only [H,hu,Nat.zero_le D,Nat.zero_le n]
  have wp : U.size+N.size ≤ W := by change U.size+n≤W;nlinarith only [H,hu,Nat.zero_le D,Nat.zero_le n]
  have wh : (n^6).size+3≤W := by have a := Init.size_power n 6;have b := Init.size_self_le n;nlinarith only [H,a,b,Nat.zero_le (D*n),Nat.zero_le D,Nat.zero_le n]
  obtain ⟨f0,pi⟩ := initBound D N W H (by change n≤W;omega)
  obtain ⟨a,b,c,_,d⟩ := Init.initCorrect D (input N)
  have lv := preLive N U n v a b c d
  have pre := safeSmall prepare (W:=W) (by simp +decide [prepare,Small,cp];omega) v f0
  have pp : cost prepare v ≤ 12*C W := pre.2.trans (Nat.mul_le_mul_right _ (by decide))
  obtain ⟨fq,fr,pd⟩ := divBound wu e pre.1 (lv 69 (by decide) (by decide))
  have tb := trialsBound p hN hn wp wu wh tr q (liveEq fr lv) fq
  have phase : Fit W z ∧ cost (trialPhase trial) q ≤ visits n U*(T+65*C W)+2 := by
    by_cases hz : q 71=0
    · refine ⟨by simpa [z,trialPhase,Stmt.eval,hz] using fq,?_⟩; rw [trialPhase,cc,if_pos hz];change 1+1 ≤ _;omega
    · refine ⟨by simpa [z,trialPhase,Stmt.eval,hz] using tb.1,?_⟩;rw [trialPhase,cc,if_neg hz];have := tb.2.2;change cost (trials trial) q ≤ visits n U*(T+65*C W) at this;omega
  have fin := safeSmall finish (W:=W) (by simp +decide [finish,checkFactor,Small,cp];omega) z phase.1
  have pf : cost finish z ≤ 30*C W := fin.2.trans (Nat.mul_le_mul_right _ (by decide))
  have vn : n+1≤visits n U := by
    unfold visits
    calc n+1 ≤ (n+1)*((n^6+1)^2*(U+1)^2) := Nat.le_mul_of_pos_right _ (by positivity)
         _ = _ := by ring
  have vu : U+1 ≤ visits n U := by
    unfold visits
    calc U+1 ≤ (U+1)*((n+1)*(n^6+1)^2*(U+1)) := Nat.le_mul_of_pos_right _ (by positivity)
         _ = _ := by ring
  have vo : 1≤visits n U := by omega
  have i0 : 46*(n+1)*C W ≤ 46*(visits n U)*C W := by gcongr
  have d0 := Nat.mul_le_mul_right (15*C W) vu
  have f1 := Nat.mul_le_mul_right (C W) vo
  have hc := overhead W
  change cost (.seq (Init.initProg D) (searchProg trial)) (input N) ≤ _
  rw [cj,searchProg,cj,cj,cj];change cost (Init.initProg D) (input N)+ (cost prepare v+(cost divs e+(cost (trialPhase trial) q+cost finish z))) ≤ _
  change cost (Init.initProg D) (input N) ≤ 46*(n+1)*C W at pi
  have ph := phase.2;change cost divs e ≤ (U+1)*(15*C W) at pd
  change _ ≤ visits n U*(T+200*C W)
  ring_nf at i0 d0 f1 ph pd pi pf pp ⊢;omega
end V7.SL.Ctrl.Price
