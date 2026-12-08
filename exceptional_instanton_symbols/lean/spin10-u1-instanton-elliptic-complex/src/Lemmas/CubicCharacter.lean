import Lemmas.RealThreeColumns
namespace Spin10InstantonComplex
abbrev CSlot := Fin 32
abbrev CGen := Option RealGen
abbrev CPhase := Fin 16 × Bool × ℤ
def cPhase (g : RealGen) (c : CSlot) : CPhase :=
  let a := applyGamma g.val.2 (evenBit5 ⟨c.val % 16, Nat.mod_lt _ (by decide)⟩)
  let b := applyGamma g.val.1 a.1
  (evenIdx16 b.1,mulPhase a.2.1 a.2.2 b.2.1 b.2.2)
def cOut (q : CPhase) (c : CSlot) : CSlot := ⟨q.1.val + (if (decide (16 ≤ c.val)) ^^ q.2.1 then 16 else 0),by split <;> have := q.1.isLt <;> omega⟩
def cSign (q : CPhase) (c : CSlot) := if q.2.1 && decide (16 ≤ c.val) then -q.2.2 else q.2.2
def cD (g : CGen) : CSlot := g.elim 16 (fun p => cOut (cPhase p 0) 0)
def cS (g : CGen) (c : CSlot) : ℤ := g.elim (if c.val < 16 then 1 else -1) (fun p => cSign (cPhase p c) c)
def cEnt (g : CGen) (r c : CSlot) : ℤ := if r = c ^^^ cD g then cS g c else 0
def cRaw (q : CPhase) (r c : CSlot) : ℤ :=
  if q.1 = (⟨r.val % 16,Nat.mod_lt _ (by decide)⟩ : Fin 16) then
    if !q.2.1 then (if (r.val < 16) = (c.val < 16) then q.2.2 else 0)
    else if !(r.val < 16) && (c.val < 16) then q.2.2 else if (r.val < 16) && !(c.val < 16) then -q.2.2 else 0 else 0
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
 theorem cShift : ∀ (g : RealGen) (c : CSlot), cOut (cPhase g c) c = c ^^^ cD (some g) := by decide +kernel
 theorem cS_sq : ∀ (g : CGen) (h : CSlot), cS g h * cS g h = 1 := by decide +kernel
 theorem cRaw_eq (q : CPhase) (r c : CSlot) : cRaw q r c = if r = cOut q c then cSign q c else 0 := by
  rcases q with ⟨b,i,s⟩
  cases i <;> by_cases hc : c.val < 16 <;> by_cases hr : r.val < 16 <;> simp [cRaw,cOut,cSign,Fin.ext_iff,hc,hr,show (16 ≤ c.val) ↔ ¬c.val < 16 by omega] <;> (try split_ifs) <;> first | rfl | omega
 theorem cubicEntry_xor (g : CGen) (t : IncTuple 2) : realGen g t = (cEnt g (t.val 0) (t.val 1) : ℝ) := by
  cases g with
  | none =>
    let J (r c : CSlot) : ℤ := if r.val % 16 = c.val % 16 then
      if !(r.val < 16) && (c.val < 16) then 1 else if (r.val < 16) && !(c.val < 16) then -1 else 0 else 0
    have H : ∀ r c : CSlot, J r c = cEnt none r c := by decide +kernel
    rw [← H]; change kahlerEntry _ _ = _; unfold J kahlerEntry; push_cast; rfl
  | some p =>
    have e (r c : CSlot) : (cRaw (cPhase p c) r c : ℝ) = spin10Entry p.val.1 p.val.2 r c := by unfold cRaw cPhase spin10Entry; push_cast; rfl
    change spin10Entry _ _ _ _ = _; rw [← e,cRaw_eq,cShift]; rfl
end Spin10InstantonComplex
