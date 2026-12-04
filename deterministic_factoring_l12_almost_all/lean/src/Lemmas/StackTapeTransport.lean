import Lemmas.FrozenMachine
namespace V7.StackTM
open AlmostAllDetFactorL12
structure Lane where
  h : ℤ
  T : ℤ → TapeSym
inductive Act where
  | pass (d : Dir)
  | write (v : TapeSym) (d : Dir)
def Act.pair (a : Act) (x : TapeSym) : TapeSym × Dir := match a with
  | .pass d => (x,d) | .write v d => (v,d)
def work (l : Lane) : Act → Lane
  | .pass d => ⟨l.h+d.delta,l.T⟩
  | .write v d => ⟨l.h+d.delta,Function.update l.T l.h v⟩
@[simp] theorem work_idle (l : Lane) : work l (.pass .S) = l := by cases l; simp [work, Dir.delta]
structure Snap (σ : Type) (k : ℕ) where
  st : σ
  io : Lane
  ws : Fin k → Lane
abbrev Table (σ : Type) (k : ℕ) := σ → TapeSym → (Fin k → TapeSym) → Option (σ × Act × (Fin k → Act))
def go {σ k} (f : Table σ k) (c : Snap σ k) : Option (Snap σ k) :=
  (f c.st (c.io.T c.io.h) (fun i => (c.ws i).T (c.ws i).h)).map fun (q,a,b) => ⟨q,work c.io a,fun i => work (c.ws i) (b i)⟩
noncomputable def labels {σ : Type} [Fintype σ] (start : σ) : σ ≃ Fin (Fintype.card σ) := by
  classical
  let e := Fintype.equivFin σ
  exact e.trans (Equiv.swap (e start) ⟨0,Fintype.card_pos_iff.mpr ⟨start⟩⟩)
@[simp] theorem label_start {σ : Type} [Fintype σ] (s : σ) : (labels s s).val = 0 := by
  classical
  simp [labels]
noncomputable def machine {σ k} [Fintype σ] (s : σ) (f : Table σ k) : MultiTapeTM where
  k := k+1
  hk := Nat.zero_lt_succ _
  q := Fintype.card σ
  hq := Fintype.card_pos_iff.mpr ⟨s⟩
  step := fun q x => (f ((labels s).symm q) (x 0) (fun i => x i.succ)).map fun (q',a,b) => (labels s q',Fin.cases (a.pair (x 0)) (fun i => (b i).pair (x i.succ)))
noncomputable def enc {σ k} [Fintype σ] (s : σ) (f : Table σ k) (c : Snap σ k) : Config (machine s f) where
  state := labels s c.st
  tapes := Fin.cases c.io.T (fun i => (c.ws i).T)
  heads := Fin.cases c.io.h (fun i => (c.ws i).h)
theorem work_cell (l : Lane) (a : Act) (z : ℤ) : (if z=l.h then (a.pair (l.T l.h)).1 else l.T z) = (work l a).T z := by
  cases a <;> by_cases h : z=l.h <;> simp [h,work,Act.pair,Function.update_of_ne]
theorem work_head (l : Lane) (a : Act) : l.h+(a.pair (l.T l.h)).2.delta = (work l a).h := by cases a <;> rfl
theorem transport_step {σ k} [Fintype σ] (s : σ) (f : Table σ k) (c : Snap σ k) :
    (machine s f).stepCfg (enc s f c) = (go f c).map (enc s f) := by
  simp only [MultiTapeTM.stepCfg, machine, enc, Equiv.symm_apply_apply, Fin.cases_zero, Fin.cases_succ, go]
  cases h : f c.st (c.io.T c.io.h) (fun i => (c.ws i).T (c.ws i).h) with
  | none => rfl
  | some v =>
    obtain ⟨q,a,b⟩ := v
    apply congrArg some
    change Config.mk _ _ _ = Config.mk _ _ _
    rw [Config.mk.injEq]; refine ⟨rfl,?_,?_⟩
    · funext i z; refine Fin.cases ?_ (fun j => ?_) i
      · exact work_cell c.io a z
      · exact work_cell (c.ws j) (b j) z
    · funext i; refine Fin.cases ?_ (fun j => ?_) i
      · exact work_head c.io a
      · exact work_head (c.ws j) (b j)
theorem transport {σ k} [Fintype σ] (s : σ) (f : Table σ k) (n) (c d : Snap σ k) (h : advances (go f) n c d) : advances (machine s f).stepCfg n (enc s f c) (enc s f d) := by
  induction n generalizing c with
  | zero => exact congrArg (enc s f) h
  | succ n ih => obtain ⟨v,hv,hr⟩ := h; exact ⟨_,by rw [transport_step,hv]; rfl,ih _ hr⟩
theorem join {α : Type} {f : α → Option α} {n m c d e} (a : advances f n c d) (b : advances f m d e) : advances f (n+m) c e := by
  induction n generalizing c with
  | zero => change c=d at a; simpa [a] using b
  | succ n ih => obtain ⟨v,hv,hr⟩ := a; rw [Nat.succ_add]; exact ⟨v,hv,ih hr⟩
end V7.StackTM
