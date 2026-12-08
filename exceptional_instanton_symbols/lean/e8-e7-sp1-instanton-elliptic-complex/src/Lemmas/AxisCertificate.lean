import Lemmas.AxisMoves
namespace E8E7Sp1InstantonComplex
-- Ordered extension of the stored two-form; by design no separate skewness checker is required.
def axEntry (g : Fin 136) (i j : Fin 112) : ℤ :=
  if i < j then bSign i * splitOp g (flipIx i) j else if j < i then -(bSign j * splitOp g (flipIx j) i) else 0
def axSets := canon35.flatMap fun s => [s,compList s]
def axRoots := pairs28.flatMap fun p => [p,(p.2,p.1)]
def axCert (q : Fin 9) (g : Fin 136) : ℤ × Fin 136 := Id.run do
  let n := g.val
  let τ := axSwap q
  if n<7 then
    if q.val < 6 then return (1,⟨τ n%136,by omega⟩)
    return (if q=7 ∨ (q=6 ∧ n=6) then -1 else 1,g)
  if n<63 then
    let (a,b) := axRoots.getD (n-7) (0,1)
    if q.val<7 then return (if τ a=0 ∨ τ b=0 then -1 else 1,⟨(7+axRoots.idxOf (τ a,τ b))%136,by omega⟩)
    if q=7 then return (-1,⟨(7+axRoots.idxOf (b,a))%136,by omega⟩)
    return (1,g)
  if n<133 then
    let s := axSets.getD (n-63) []
    if q.val<7 then
      let u := s.map τ
      let v := u.insertionSort (· ≤ ·)
      return (if (s.contains q.val && s.contains (q.val+1)) != (v.contains 0) then -1 else 1,⟨(63+axSets.idxOf v)%136,by omega⟩)
    if q=7 then return (-invSign s (compList s),⟨(63+axSets.idxOf (compList s))%136,by omega⟩)
    return (1,g)
  if q=8 then return (-1,if n=134 then 135 else if n=135 then 134 else g)
  return (1,g)
def axExtra (q : Fin 9) (g : Fin 136) : ℤ := if q=6 ∧ g.val<6 then -1 else 0
def AxTest (q : Fin 9) (g : Fin 136) (i j : Fin 112) : Prop :=
  axSign q i * axSign q j * axEntry g (axMove q i) (axMove q j) = (axCert q g).1 * axEntry (axCert q g).2 i j + axExtra q g * axEntry 6 i j
instance (q g i j) : Decidable (AxTest q g i j) := by unfold AxTest; infer_instance
set_option trace.profiler true in
set_option trace.profiler.threshold 1 in
example : ∀ i j : Fin 112, AxTest 6 120 i j := by decide +kernel
end E8E7Sp1InstantonComplex
