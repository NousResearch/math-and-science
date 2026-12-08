import Lemmas.SplitModel
namespace E8E7Sp1InstantonComplex
def axSwap (q a : ℕ) := if a=q then q+1 else if a=q+1 then q else a
def axPairMove (q : Fin 9) (i : Fin 28) : ℕ :=
  let (a,b) := pairOf i
  let (u,v) := (axSwap q a,axSwap q b)
  pairs28.idxOf (min u v,max u v)
def axMove (q : Fin 9) (i : Fin 112) : Fin 112 :=
  if q.val < 7 then ⟨(i.val/28*28+axPairMove q (pairIx i))%112,by omega⟩
  else if q.val = 7 then ⟨i.val/56*56+(1-i.val%56/28)*28+i.val%28,by omega⟩
  else ⟨(i.val+56)%112,by omega⟩
def axNeg (q : Fin 9) (i : Fin 112) : Bool :=
  if q.val < 7 then
    let (a,b) := pairOf (pairIx i)
    (decide (axSwap q a > axSwap q b)) != (a == 0 || b == 0)
  else if q.val = 7 then dneg i else tneg i
def axSign (q : Fin 9) (i : Fin 112) : ℤ := if axNeg q i then -1 else 1
private theorem axMoveInv' : ∀ (q : Fin 9) (i : Fin 112), axMove q (axMove q i) = i := by decide +kernel
theorem axMoveInv (q : Fin 9) : Function.Involutive (axMove q) := axMoveInv' q
private theorem axDesc : ∀ (i : Fin 112), i ≠ 0 → ∃ q : Fin 9, axMove q i < i := by decide +kernel
theorem axis_orbit (P : Fin 112 → Prop) (h0 : P 0) (h : ∀ q i, P i → P (axMove q i)) (i : Fin 112) : P i := by
  induction i using Fin.strong_induction_on with
  | h i ih =>
    by_cases hz : i = 0
    · simpa [hz] using h0
    · obtain ⟨q,hq⟩ := axDesc i hz
      simpa only [axMoveInv' q i] using h q _ (ih _ hq)
end E8E7Sp1InstantonComplex
