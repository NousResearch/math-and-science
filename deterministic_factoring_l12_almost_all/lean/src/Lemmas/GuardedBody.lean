import Lemmas.GuardedKernel
namespace V7
noncomputable section
abbrev affinePair (N : ℕ) := ZMod N × ZMod N
def guardBody {N : ℕ} (a b : ZMod N) (n : ℕ) (rs : List ℕ) (Q : affinePair N) : Except ℕ (affinePair N) := do
  let mut P := Q
  for r in rs do
    if r % 2 = 1 then
      for _ in List.range n do
        P ← r.bits.reverse.tail.foldlM (curveStep a b P) P
  return P
theorem guardedScan {N p q : ℕ} [Fact p.Prime] [Fact q.Prime] {hp : p∣N} {hq : q∣N} (hN : 0<N) {a b : ZMod N} {A : (Wred hp a b).Point} {B : (Wred hq a b).Point} {m r : ℕ} (hm : Odd m) (hA : m • A=0) (hB : ¬ Even B) (hr : r ≠ 0) {P : affinePair N} (hP : bothRep hp hq a b A B P) : guardedPost N (r.bits.reverse.tail.foldlM (curveStep a b P) P) (bothRep hp hq a b (r • A) (r • B)) := by
  let R (k : ℕ) := bothRep hp hq a b (k • A) (k • B)
  have hs (k : ℕ) (Q : affinePair N) (bit : Bool) (hQ : R k Q) : guardedPost N (curveStep a b P Q bit) (R (Nat.bit bit k)) := guardedKernelBit hN hm hA hB hP hQ bit
  have h := guardedFold (curveStep a b P) (fun k b => Nat.bit b k) R hs r.bits.reverse.tail 1 P (by simpa only [R,one_nsmul] using hP)
  rwa [guardedBits hr] at h
private theorem postMono {α : Type} {N : ℕ} {e : Except ℕ α} {P Q : α → Prop} (hp : guardedPost N e P) (hq : ∀ a, P a → Q a) : guardedPost N e Q := by cases e with | error _ => exact hp | ok a => exact hq a hp
set_option maxHeartbeats 60000 in
 theorem guardedBodySpec {N p q : ℕ} [Fact p.Prime] [Fact q.Prime] {hp : p∣N} {hq : q∣N} (hN : 0<N) {a b : ZMod N} {A : (Wred hp a b).Point} {B : (Wred hq a b).Point} {m : ℕ} (hm : Odd m) (hA : m • A=0) (hB : ¬ Even B) (rs : List ℕ) (n : ℕ) {Q : affinePair N} (hQ : bothRep hp hq a b A B Q) :
  let t := ((rs.filter (fun r => r%2==1)).map (fun r => r^n)).prod
  guardedPost N (guardBody a b n rs Q) (fun P => Odd t ∧ bothRep hp hq a b (t • A) (t • B) P) := by
  let R (k : ℕ) (P : affinePair N) := Odd k ∧ bothRep hp hq a b (k • A) (k • B) P
  have start : R 1 Q := ⟨odd_one,by simpa only [one_nsmul] using hQ⟩
  have step (k r : ℕ) (P : affinePair N) (hr : Odd r) (hk : R k P) : guardedPost N (r.bits.reverse.tail.foldlM (curveStep a b P) P) (R (k*r)) := by
    have Hk : m • (k • A) = 0 := by rw [smul_comm,hA,nsmul_zero]
    have hb' : ¬ Even (k • B) := fun h => hB ((guardedOddEven hk.1).mp h)
    have hr' : r ≠ 0 := by intro e;subst r;simpa using hr
    apply postMono (guardedScan hN hm Hk hb' hr' hk.2)
    intro z hz;exact ⟨hk.1.mul hr,by simpa only [mul_nsmul] using hz⟩
  let upd (k r : ℕ) := if r%2=1 then k*r^n else k
  have htot : rs.foldl upd 1 = ((rs.filter (fun r => r%2==1)).map (fun r => r^n)).prod := by rw [guardedSchedule,one_mul]
  change guardedPost N (guardBody a b n rs Q) (R _)
  rw [←htot]
  unfold guardBody
  apply guardedBind (H := R (rs.foldl upd 1))
  · apply guardedForAux _ upd R _ rs 1 Q start
    intro k P r hP
    by_cases hr : r%2=1
    · simp only [hr,ite_true,upd]
      apply guardedBind (H := R (k*r^n))
      · have ht : (List.range n).foldl (fun k (_ : ℕ) => k*r) k = k*r^n := by rw [guardedRepeat,List.length_range]
        rw [←ht];apply guardedForAux _ (fun k _ => k*r) R _ _ k P hP
        intro k' P' _ hP'; apply guardedBind (step k' r P' (Nat.odd_iff.mpr hr) hP');intro z hz;exact ⟨z,rfl,hz⟩
      · intro z hz;exact ⟨z,rfl,hz⟩
    · simp only [hr,ite_false,upd];exact ⟨P,rfl,hP⟩
  · intro P hP;exact hP
end
end V7
