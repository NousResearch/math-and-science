import Lemmas.StackTapeTransport
namespace V7.StackTM
open AlmostAllDetFactorL12
def sym : Bool → TapeSym | false => .zero | true => .one
def word (h : ℤ) : List Bool → ℤ → TapeSym
  | [] => fun _ => .blank
  | b::bs => Function.update (word (h+1) bs) h (sym b)
theorem word_below (h z : ℤ) (bs) (hz : z<h) : word h bs z = .blank := by
  induction bs generalizing h with
  | nil => rfl
  | cons b bs ih => rw [word, Function.update_of_ne (by omega : z≠h)]; exact ih _ (by omega)
@[simp] theorem word_here (h : ℤ) (b bs) : word h (b::bs) h = sym b := by simp [word]
def loc (h : ℤ) (bs : List Bool) : Lane := ⟨h, word h bs⟩
@[simp] theorem loc_top (h : ℤ) (bs) : (loc h bs).T (loc h bs).h = (bs.head?.map sym).getD .blank := by cases bs <;> simp [loc, word]
@[simp] theorem loc_pop (h : ℤ) (b bs) : work (loc h (b::bs)) (.write .blank .R) = loc (h+1) bs := by
  simp only [loc, work, Dir.delta, word, Function.update_idem, Lane.mk.injEq, true_and]
  funext z; by_cases hz : z=h
  · subst z; simp [word_below (h+1) h bs (by omega)]
  · simp [Function.update_of_ne hz]
@[simp] theorem loc_push (h : ℤ) (b bs) : work (work (loc h bs) (.pass .L)) (.write (sym b) .S) = loc (h-1) (b::bs) := by
  simp [work,loc,word,Dir.delta,sub_eq_add_neg]
inductive Phase (k q : ℕ) where
  | load | rewind | run (n : Fin q) | mid (n : Fin q) (out : Option (Fin k × Bool)) | emit | stop
  deriving DecidableEq, Fintype
abbrev zeroW (P : StackProg) : Fin P.k := ⟨0,P.hk⟩
abbrev zeroQ (P : StackProg) : Fin P.q := ⟨0,P.hq⟩
abbrev idle : Act := .pass .S
def oneA {k} (i : Fin k) (v : Act) (j : Fin k) : Act := if j=i then v else idle
def treat {α} (e z o : α) : TapeSym → α | .blank => e | .zero => z | .one => o
def table (P : StackProg) : Table (Phase P.k P.q) P.k
  | .load, x, _ => if x = .blank then some (.rewind,.pass .L,oneA (zeroW P) (.pass .L)) else some (.load,.write .blank .R,oneA (zeroW P) (.write x .R))
  | .rewind, _, v => if v (zeroW P) = .blank then some (.run (zeroQ P),.pass .R,oneA (zeroW P) (.pass .R)) else some (.rewind,.pass .L,oneA (zeroW P) (.pass .L))
  | .run q, _, v => match P.op q with
    | .halt => some (.emit,idle,fun _ => idle)
    | .push i b n => some (.mid n (some (i,b)),idle,oneA i (.pass .L))
    | .peek i e z o => some (.mid (treat e z o (v i)) none,idle,fun _ => idle)
    | .pop i e z o => some (.mid (treat e z o (v i)) none,idle,oneA i (if v i = .blank then idle else .write .blank .R))
  | .mid n none, _, _ => some (.run n,idle,fun _ => idle)
  | .mid n (some (i,b)), _, _ => some (.run n,idle,oneA i (.write (sym b) .S))
  | .emit, _, v => if v (zeroW P) = .blank then some (.stop,.write .blank .S,fun _ => idle) else some (.emit,.write (v (zeroW P)) .R,oneA (zeroW P) (.pass .R))
  | .stop, _, _ => none
def runSnap (P : StackProg) (io : Lane) (H : Fin P.k → ℤ) (c : Fin P.q × Store P) : Snap (Phase P.k P.q) P.k := ⟨.run c.1,io,fun i => loc (H i) (c.2 i)⟩
theorem lane_act {k} (w : Fin k → Lane) (i : Fin k) (v : Act) : (fun j => work (w j) (oneA i v j)) = Function.update w i (work (w i) v) := by
  funext j; by_cases h : j=i <;> simp [oneA,h,Function.update_of_ne]
theorem loc_update {k} (H : Fin k → ℤ) (c : Fin k → List Bool) (i : Fin k) (h bs) : (fun j => loc (Function.update H i h j) (Function.update c i bs j)) = Function.update (fun j => loc (H j) (c j)) i (loc h bs) := by
  funext j; by_cases v : j=i <;> simp [v,Function.update_of_ne]
theorem two {α : Type} {f : α → Option α} {c d} (h : (f c).bind f = some d) : advances f 2 c d := by
  cases e : f c with
  | none => simp [e] at h
  | some v => exact ⟨v,e,d,by simpa [e] using h,rfl⟩
theorem stepTwo (P : StackProg) (io : Lane) (H) (c d : Fin P.q × Store P) (hs : stackStep P c = some d) : ∃ J, advances (go (table P)) 2 (runSnap P io H c) (runSnap P io J d) := by
  obtain ⟨q,S⟩ := c
  cases ho : P.op q with
  | halt => simp [stackStep,ho] at hs
  | push i b n =>
    simp [stackStep,ho] at hs; subst d
    refine ⟨Function.update H i (H i-1),two ?_⟩
    simp [go,table,runSnap,ho,lane_act,loc_update]
  | peek i e z o =>
    cases hv : S i with
    | nil => simp [stackStep,ho,hv] at hs; subst d; exact ⟨H,two (by simp [go,table,runSnap,hv,treat,ho])⟩
    | cons b bs => cases b <;> simp [stackStep,ho,hv] at hs <;> subst d <;> exact ⟨H,two (by simp [go,table,runSnap,hv,treat,ho,sym])⟩
  | pop i e z o =>
    cases hv : S i with
    | nil => simp [stackStep,ho,hv] at hs; subst d; exact ⟨H,two (by simp [go,table,runSnap,hv,treat,ho,oneA])⟩
    | cons b bs => cases b <;> simp [stackStep,ho,hv] at hs <;> subst d <;> exact ⟨Function.update H i (H i+1),two (by simp [go,table,runSnap,ho,hv,treat,sym,lane_act,loc_update])⟩
theorem coreRun (P : StackProg) (io : Lane) (H) (s : ℕ) (c d : Fin P.q × Store P) (hs : advances (stackStep P) s c d) : ∃ J, advances (go (table P)) (2*s) (runSnap P io H c) (runSnap P io J d) := by
  induction s generalizing H c with
  | zero => change c=d at hs; subst d; exact ⟨H,rfl⟩
  | succ s ih => obtain ⟨v,hv,hr⟩ := hs; obtain ⟨I,hI⟩ := stepTwo P io H c v hv; obtain ⟨J,hJ⟩ := ih I v hr; exact ⟨J,by simpa [Nat.mul_succ,Nat.add_comm] using join hI hJ⟩
end V7.StackTM
