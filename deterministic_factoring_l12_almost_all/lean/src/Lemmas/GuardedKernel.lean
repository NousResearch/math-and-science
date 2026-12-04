import Lemmas.GuardedLift
import Lemmas.GuardedFold
import Lemmas.GuardedReduction
namespace V7
noncomputable section
open WeierstrassCurve.Affine
def guard {N : ℕ} (x : ZMod N) : Except ℕ (ZMod N) :=
  let d := N.gcd x.val
  if d = 1 then .ok x⁻¹ else .error (if d < N then d else 0)
def curveStep {N : ℕ} (a b : ZMod N) (Q P : ZMod N × ZMod N) (bit : Bool) : Except ℕ (ZMod N × ZMod N) := do
  let (x,y) := P
  let e ← guard (2*y)
  let v := (3*x^2+2*a*x+b)*e
  let z := v^2-a-2*x
  let w := v*(x-z)-y
  if !bit then return (z,w)
  let f ← guard (Q.1-z)
  let l := (Q.2-w)*f
  let h := l^2-a-z-Q.1
  return (h,l*(z-h)-w)
abbrev red {N r : ℕ} (h : r ∣ N) := ZMod.castHom h (ZMod r)
theorem guardedGuardPost {N r : ℕ} (hn : 0<N) (hr : r∣N) (x : ZMod N) (hx : red hr x ≠ 0) : guardedPost N (guard x) (fun y => x*y=1) := by
  rcases guardedReduction hn hr x hx with ⟨d,e,h⟩ | ⟨y,e,hy,_⟩
  · change guard x = _ at e; rw [e];exact h
  · change guard x = _ at e; rw [e];exact hy
abbrev Wred {N p : ℕ} [Fact p.Prime] (hp : p∣N) (a b : ZMod N) := markedWE (red hp a) (red hp b)
def bothRep {N p q : ℕ} [Fact p.Prime] [Fact q.Prime] (hp : p∣N) (hq : q∣N) (a b : ZMod N) (T : (Wred hp a b).Point) (S : (Wred hq a b).Point) (P : ZMod N × ZMod N) : Prop := coordRep (red hp) a b P T ∧ coordRep (red hq) a b P S
private theorem mapInv {N r : ℕ} (hr : r∣N) {x y : ZMod N} (h : x*y=1) : red hr x*red hr y=1 := by rw [← map_mul,h,map_one]
private theorem bitSmul {G : Type*} [AddCommGroup G] (B : G) (k : ℕ) (b : Bool) : Nat.bit b k • B = if b then k • B + k • B + B else k • B + k • B := by cases b <;> simp [Nat.bit_val,add_nsmul,two_mul]
 theorem guardedKernelBit {N p q : ℕ} [Fact p.Prime] [Fact q.Prime] {hp : p∣N} {hq : q∣N} (hN : 0<N) {a b : ZMod N} {A : (Wred hp a b).Point} {B : (Wred hq a b).Point} {m : ℕ} (hm : Odd m) (hA : m • A=0) (hB : ¬ Even B) {Q P : ZMod N × ZMod N} (hQ : bothRep hp hq a b A B Q) {k : ℕ} (hP : bothRep hp hq a b (k • A) (k • B) P) (bit : Bool) :
  guardedPost N (curveStep a b Q P bit) (bothRep hp hq a b (Nat.bit bit k • A) (Nat.bit bit k • B)) := by
  obtain ⟨x,y⟩ := P
  have hy : red hp (2*y) ≠ 0 := by
    obtain ⟨H,e⟩ := hP.1
    have hk : m • (k • A) = 0 := by rw [smul_comm,hA,nsmul_zero]
    rw [←e] at hk
    simpa only [map_mul,map_ofNat] using guardedOddY hm hk
  unfold curveStep
  apply guardedBind (guardedGuardPost hN hp _ hy)
  intro t ht
  let v := (3*x^2+2*a*x+b)*t; let z := v^2-a-2*x; let w := v*(x-z)-y
  have dp := guardedLiftDouble _ hP.1 (mapInv hp ht)
  have dq := guardedLiftDouble _ hP.2 (mapInv hq ht)
  change coordRep _ a b (z,w) _ at dp dq
  cases bit with
  | false => rw [bitSmul,bitSmul];exact ⟨dp,dq⟩
  | true =>
    have hx : red hq (Q.1-z) ≠ 0 := by
      obtain ⟨H,e⟩ := hQ.2; obtain ⟨K,d⟩ := dq
      rw [map_sub]; apply sub_ne_zero.mpr; apply guardedXSeparation (e ▸ hB); rw [d];exact ⟨_,rfl⟩
    apply guardedBind (guardedGuardPost hN hq _ hx)
    intro u hu
    rw [bitSmul,bitSmul]
    exact ⟨guardedLiftAdd _ dp hQ.1 (mapInv hp hu),guardedLiftAdd _ dq hQ.2 (mapInv hq hu)⟩
end
end V7
