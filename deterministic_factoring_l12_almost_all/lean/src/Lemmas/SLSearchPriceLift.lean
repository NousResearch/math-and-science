import Lemmas.SLSearchPriceInit
namespace V7.SL.Ctrl.Price
lemma liftPrice (p : Ctrl.Stmt 64) (v : Mem) : cost (liftTrial p) v = cost p (restrict v) := by
  induction p generalizing v with
  | skip | lit | set => rfl
  | seq p q a b => simp only [liftTrial,cj,a,b,(liftCorrect ..).1]
  | cond r p q a b => simp only [liftTrial,cc,a,b,restrict];rfl
  | rep r p a =>
    have sc : Function.Semiconj restrict (liftTrial p).eval p.eval := fun x => (liftCorrect p x).1
    have e (i : ℕ) := sc.iterate_right i v
    simp only [liftTrial,cr,a,e];rfl
def policy (N U n : ℕ) (r : Reg) (x : ℕ) : Prop := match r.val with
  | 65 => x = n^6 | 66 => x=N | 67 => x=U | 68 => x=n | 69 => x≤U | 70 => x=n^6-1 | 73 => 1≤x ∧ x≤n | 74 => 2≤x ∧ x≤n^6 | 75 => 1≤x ∧ x≤n^6 | 76 | 77 => 1≤x ∧ x≤U | _ => True
lemma feedFit {W} (v : Mem) (fv : Fit W v) (hw : 2 ≤ W) (he : v 73+3 ≤ W) (hm : (v 77).size+(v 66).size ≤ W) : Fit W (feed.eval v) ∧ cost feed v ≤ 12*C W := by
  have hpow : (2^(v 73+2)).size ≤ W := by rw [Nat.size_pow];omega
  have prod := (Init.size_prod (v 77) (v 66)).trans hm
  have w : Init.writesFit W feed v := by
    simp +decide only [feed,cp,Init.writesFit,setAt,litAt,Op.val,ite_true,ite_false]
    repeat' constructor
    all_goals first | exact fv _ | exact prod | exact hpow | exact (Init.size_self_le _).trans (by omega) | exact (Nat.size_le_size (Nat.div_le_self ..)).trans prod | exact (Nat.size_le_size (Nat.mod_le ..)).trans ((Nat.size_le_size (Nat.div_le_self ..)).trans prod)
  have h := measure feed v fv w (by trivial)
  exact ⟨h.1,by simpa only [show mult feed=1 from rfl,show Init.ticks feed v=12 from rfl,one_mul,Nat.mul_comm] using h.2⟩
def Contract (N U n W T : ℕ) (p : V7.SL.Stmt 64) := ∀ t : Ctrl.Vec 64, Fit W t → t 0=N → t 1=U → t 2=n → 2≤t 3 → t 3≤n^6 → 1≤t 4 → t 4≤n^6 → 1≤t 5 → t 5≤U → t 6<N → Fit W (p.eval t) ∧ V7.SL.price p t ≤ T
lemma liftNative (p : V7.SL.Stmt 64) (v : Mem) {W T} (hp : Fit W (p.eval (restrict v)) ∧ V7.SL.price p (restrict v) ≤ T) (fv : Fit W v) : Fit W ((liftTrial (Shared.read p)).eval v) ∧ cost (liftTrial (Shared.read p)) v ≤ T := by
  obtain ⟨eq,fr⟩ := liftCorrect (Shared.read p) v
  rw [Shared.readEval] at eq
  refine ⟨?_,?_⟩
  · intro i; by_cases h : i.val<64
    · let j : Fin 64 := ⟨i.val,h⟩;have ij : low j=i := Fin.ext rfl
      have hh := hp.1 j;rw [←eq] at hh;change ((liftTrial (Shared.read p)).eval v (low j)).size ≤ _ at hh;rwa [ij] at hh
    · rw [fr i (by omega)];exact fv i
  · rw [liftPrice];change V7.SL.price (emit _ (Shared.read p)) _ ≤ _;rw [Shared.roundtrip];exact hp.2
end V7.SL.Ctrl.Price
