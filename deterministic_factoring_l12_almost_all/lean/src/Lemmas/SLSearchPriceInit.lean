import Lemmas.SLSearchPriceScan
import Lemmas.SLInitFit
import Lemmas.SLInitTicks
namespace V7.SL.Ctrl.Price
def productive : Prog → Prop | .skip => False | .seq p q | .cond _ p q => productive p ∧ productive q | .rep _ p => productive p | _ => True
def mult : Prog → ℕ | .seq p q | .cond _ p q => max (mult p) (mult q) | .rep _ p => mult p+1 | _ => 1
lemma mpos (p : Prog) : 1 ≤ mult p := by induction p <;> simp_all [mult,le_max_iff]
lemma tickPos (p : Prog) (v : Mem) (h : productive p) : 1 ≤ Init.ticks p v := by
  induction p generalizing v with
  | skip => exact h.elim
  | seq p q a b => have := a v h.1; simp only [Init.ticks];omega
  | _ => simp [Init.ticks]
lemma measure (p : Prog) (v : Mem) {W} (hv : Fit W v) (hw : Init.writesFit W p v) (hp : productive p) : Fit W (p.eval v) ∧ cost p v ≤ mult p*C W*Init.ticks p v := by
  induction p generalizing v with
  | skip => exact hp.elim
  | lit d z => simpa [mult,Init.ticks] using litBound hv d z hw
  | set o d x y => simpa [mult,Init.ticks] using setBound hv o d x y hw
  | seq p q a b =>
    obtain ⟨f,g⟩ := a v hv hw.1 hp.1;obtain ⟨j,l⟩ := b _ f hw.2 hp.2
    refine ⟨j,?_⟩; rw [cj,mult,Init.ticks,Nat.mul_add];gcongr <;> first | exact g.trans (by gcongr;exact le_max_left ..) | exact l.trans (by gcongr;exact le_max_right ..)
  | cond r p q a b =>
    have bo : 1 ≤ max (mult p) (mult q)*C W := by have a := (mpos p).trans (le_max_left (mult p) (mult q));have b := overhead W;exact Nat.mul_pos (by omega) (by omega)
    by_cases h : v r=0
    · simp only [Init.writesFit,h,ite_true] at hw;obtain ⟨f,g⟩ := a v hv hw hp.1
      refine ⟨by simpa [Stmt.eval,h] using f,?_⟩;simp only [cc,mult,Init.ticks,h,ite_true,Nat.mul_add,Nat.mul_one];have hh : mult p*C W*Init.ticks p v ≤ max (mult p) (mult q)*C W*Init.ticks p v := by gcongr;exact le_max_left ..
      omega
    · simp only [Init.writesFit,h,ite_false] at hw;obtain ⟨f,g⟩ := b v hv hw hp.2
      refine ⟨by simpa [Stmt.eval,h] using f,?_⟩;simp only [cc,mult,Init.ticks,h,ite_false,Nat.mul_add,Nat.mul_one];have hh : mult q*C W*Init.ticks q v ≤ max (mult p) (mult q)*C W*Init.ticks q v := by gcongr;exact le_max_right ..
      omega
  | rep r p a =>
    let u j := (p.eval^[j]) v
    have inv (j) (hj : j ≤ v r) : Fit W (u j) := by
      induction j with
      | zero => exact hv
      | succ j ih => change Fit W ((p.eval^[j+1]) v); rw [Function.iterate_succ_apply'];exact (a (u j) (ih (by omega)) (hw j (by omega)) hp).1
    let T := ∑ j ∈ Finset.range (v r), Init.ticks p (u j)
    have sc : (∑ j ∈ Finset.range (v r),cost p (u j)) ≤ mult p*C W*T := by
      unfold T;rw [Finset.mul_sum];exact Finset.sum_le_sum fun i hi => (a (u i) (inv i (Finset.mem_range.mp hi).le) (hw i (Finset.mem_range.mp hi)) hp).2
    have ct : v r ≤ T := by simpa [T] using Finset.sum_le_sum (s:=Finset.range (v r)) (f:=fun _ => 1) (fun i _ => tickPos p (u i) hp)
    have ho := overhead W;have fw := hv r
    have m := Nat.mul_le_mul (show v r ≤ T from ct) (show 8*(v r).size+13 ≤ C W by omega)
    refine ⟨inv _ le_rfl,?_⟩;rw [cr];change 5*(v r).size+2+((∑ i ∈ Finset.range (v r),cost p (u i))+v r*(8*(v r).size+13)+1) ≤ (mult p+1)*C W*(1+T)
    nlinarith only [sc,m,ho,fw,Nat.zero_le (mult p*C W)]
def input (N : ℕ) : Mem := fun i => if i=0 then N else 0
theorem initBound (D N W : ℕ) (hw : Init.width D N ≤ W) (hn : N.size ≤ W) : Fit W ((Init.initProg D).eval (input N)) ∧ cost (Init.initProg D) (input N) ≤ 46*(N.size+1)*C W := by
  have hw0 := Init.initWidth D (input N)
  have mono (p : Prog) (v : Mem) {L W : ℕ} (h : L ≤ W) (s : Init.writesFit L p v) : Init.writesFit W p v := by
    induction p generalizing v with
    | skip => trivial
    | lit | set => exact s.trans h
    | seq p q a b => exact ⟨a _ s.1,b _ s.2⟩
    | cond r p q a b => by_cases hr : v r=0 <;> simp [Init.writesFit,hr] at s ⊢ <;> first | exact a _ s | exact b _ s
    | rep r p a => exact fun i hi => a _ (s i hi)
  have f0 : Fit W (input N) := by intro i;by_cases e : i=0 <;> simp [input,e,hn]
  have pp : productive (Init.initProg D) := by simp +decide [productive,Init.initProg,Ctrl.initCode,InitPortable.initProg,InitPortable.preCode,InitPortable.argCode,InitPortable.cutCode,InitPortable.hCode,InitPortable.sqrtProg,InitPortable.step,InitPortable.prep,InitPortable.Code.compile,Ctrl.initTarget]
  obtain ⟨a,b⟩ := measure _ _ f0 (mono _ _ (by simpa [input] using hw) hw0) pp
  refine ⟨a,b.trans ?_⟩; have hm : mult (Init.initProg D)=2 := rfl
  rw [hm];have t := Init.ticksBound D (input N);change Init.ticks _ _ ≤ 23*(N.size+1) at t;grw [t];ring_nf; rfl
end V7.SL.Ctrl.Price
