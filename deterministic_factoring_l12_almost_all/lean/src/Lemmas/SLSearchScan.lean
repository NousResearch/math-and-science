import Lemmas.SLSearchSyntax
namespace V7.SL.Ctrl
abbrev Prog := Stmt 96
/-- The first t-64 outer registers hold read-only parameters, including N in 66. -/
def Spec (N t : ℕ) (p : Prog) (f : Mem → Option ℕ) := ∀ e v : Mem, e 66 = N → Agree t v e → Agree t (p.eval v) e ∧ latch (p.eval v) = (latch v).or (f e)
def bump (c : Reg) : Prog := .seq (.lit 80 1) (.set .add c c 80)
def scan (c count : Reg) (start : ℕ) (p : Prog) : Prog := .seq (.lit c start) (.rep count (.seq p (bump c)))
theorem evalBump (c : Reg) (h : c.val < 78) (v : Mem) : (bump c).eval v = Function.update (Function.update v 80 1) c (v c+1) := by
  have ne : c ≠ 80 := by intro h';subst c;contradiction
  simp [bump,Stmt.eval,Op.val,Function.update_of_ne ne]
theorem scanCorrect {N : ℕ} (c count : Reg) (start : ℕ) (p : Prog) (f : Mem → Option ℕ) (lc : 73 ≤ c.val) (uc : c.val < 78) (lo : 64 ≤ count.val) (hi : count.val < c.val) (body : Spec N (c.val+1) p f) :
    Spec N c.val (scan c count start p) (fun e => firstIndex start (e count) fun x => f (Function.update e c x)) := by
  intro e v hN hv
  let w := Function.update v c start
  let step := (Stmt.seq p (bump c)).eval
  have cne : (66:Reg) ≠ c := by intro h;subst c;contradiction
  have an : (78:Reg) ≠ c := by intro h;subst c;contradiction
  have bn : (79:Reg) ≠ c := by intro h;subst c;contradiction
  have stepok (s : Mem) (hs : Agree c.val s e) : Agree c.val (step s) e ∧ step s c = s c+1 ∧ latch (step s) = (latch s).or (f (Function.update e c (s c))) := by
    obtain ⟨hb,ha⟩ := body (Function.update e c (s c)) s (by simpa [Function.update_of_ne cne] using hN) (agreeExtend hs)
    have he := hb c (by omega) (by omega)
    simp only [Function.update_self] at he
    change Agree c.val ((bump c).eval (p.eval s)) e ∧ (bump c).eval (p.eval s) c = _ ∧ latch ((bump c).eval (p.eval s)) = _
    rw [evalBump c uc]
    exact ⟨agreeWrite (agreeWrite (agreeDrop hb) (Or.inr (by change c.val ≤ 80;omega)) _) (Or.inr le_rfl) _, by simp [he], by rw [latchWrite an bn,latchWrite (by decide : (78:Reg) ≠ 80) (by decide : (79:Reg) ≠ 80),ha]⟩
  have hw : Agree c.val w e := agreeWrite hv (Or.inr le_rfl) _
  have countW := hw count lo hi
  have lW : latch w = latch v := latchWrite an bn _
  have res := iterateFirst step (fun u => u c) latch (fun u => Agree c.val u e) (fun x => f (Function.update e c x)) stepok (w count) w hw
  change Agree c.val (step^[w count] w) e ∧ latch (step^[w count] w) = _
  exact ⟨res.1, by simpa [lW,countW,show w c = start from Function.update_self ..] using res.2.2⟩
end V7.SL.Ctrl
