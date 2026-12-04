import Lemmas.FrameSupport
namespace F4InstantonComplex.FrameCert
def ix (i : Fin 26) : Fin 8 := ⟨(i.val+6)%8,by omega⟩
def slot (o : ℕ) (i : Fin 26) : ℚ := if o ≤ i.val ∧ i.val < o+8 then 1 else 0
def sing (i : Fin 8) (v : ℚ) (k : Fin 8) := if k=i then v else 0
def cs (i : Fin 8) : ℚ := if i=0 then 1 else -1
def omb (i j k : Fin 8) (v w : ℚ) := if i.val ^^^ j.val = k.val then sign i j * (cs i*v) * (cs j*w) else 0
theorem qc_sing (i v) : qc (sing i v) = sing i (cs i*v) := by funext k; by_cases h : k=i <;> by_cases z : i=0 <;> by_cases w : k=0 <;> simp_all [qc,sing,cs]
theorem qo_sing (i j v w k) : qo (qc (sing i v)) (qc (sing j w)) k = omb i j k v w := by
  rw [qc_sing,qc_sing]; unfold qo; rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]; simp [sing,omb]; intro a _ h; simp [sing,h]; simp
  · intro a _ h; simp [sing,h]
  · simp
theorem qd_sing (i j v w) : qd (sing i v) (sing j w) = if i=j then v*w else 0 := by
  unfold qd; rw [Finset.sum_eq_single i]
  · simp [sing]
  · intro a _ h; simp [sing,h]
  · simp
theorem ux : ∀ i, (u i).x = sing (ix i) (slot 2 i) := by decide +kernel
theorem uy : ∀ i, (u i).y = sing (ix i) (slot 10 i) := by decide +kernel
theorem uz : ∀ i, (u i).z = sing (ix i) (slot 18 i) := by decide +kernel
def bp (i j : Fin 26) : QA :=
  let a := u i; let b := u j; let z := ix i; let t := ix j
  let d := fun n => if z=t then slot n i*slot n j else 0
  let o := fun n m k => omb z t k (slot n i) (slot m j) + omb t z k (slot n j) (slot m i)
  ⟨a.a*b.a+d 18+d 10, a.b*b.b+d 18+d 2, a.c*b.c+d 10+d 2,
   fun k => (o 18 10 k+(a.b+a.c)*sing t (slot 2 j) k+(b.b+b.c)*sing z (slot 2 i) k)/2,
   fun k => (o 2 18 k+(a.c+a.a)*sing t (slot 10 j) k+(b.c+b.a)*sing z (slot 10 i) k)/2,
   fun k => (o 10 2 k+(a.a+a.b)*sing t (slot 18 j) k+(b.a+b.b)*sing z (slot 18 i) k)/2⟩
theorem bp_spec (i j) : qm (u i) (u j) = bp i j := by simp only [qm,bp,ux,uy,uz,qd_sing,qo_sing]
end F4InstantonComplex.FrameCert
