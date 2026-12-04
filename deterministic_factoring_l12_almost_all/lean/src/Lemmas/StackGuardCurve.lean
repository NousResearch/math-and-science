import Lemmas.StackGuardRegisters
import Lemmas.GuardedSplitter
namespace V7.GuardNat
def add (N x y:ℕ) := (x+y)%N
def mul (N x y:ℕ) := (x*y)%N
def sub (N x y:ℕ) := (x+N-y%N)%N
@[simp] theorem cast_add (N x y:ℕ) : ((add N x y:ℕ):ZMod N)=(x:ZMod N)+y := by simp [add,ZMod.natCast_mod]
@[simp] theorem cast_mul (N x y:ℕ) : ((mul N x y:ℕ):ZMod N)=(x:ZMod N)*y := by simp [mul,ZMod.natCast_mod]
@[simp] theorem cast_sub {N:ℕ} (hN:0<N) (x y:ℕ) : ((sub N x y:ℕ):ZMod N)=(x:ZMod N)-y := by
  have hy := Nat.mod_lt y hN
  simp [sub,ZMod.natCast_mod,Nat.cast_sub (show y%N≤x+N by omega)]
def inverse (N x : ℕ) : Except ℕ ℕ := let s := iter N N.size ⟨N,x%N,0,1⟩; if s.a=1 then .ok s.u else .error (if s.a<N then s.a else 0)
theorem inverseEq {N:ℕ} (hN:1<N) (x:ℕ) : (inverse N x).map (fun n : ℕ => (n:ZMod N)) = V7.guard (x:ZMod N) := by
  have H := (guardRefines hN (x:ZMod N)).2.2.2.2
  simp only [ZMod.val_natCast] at H
  rw [←H];unfold inverse answer;dsimp only;split <;> rfl
abbrev Point := ℕ × ℕ
def pointCast (N:ℕ) (p:Point) : ZMod N × ZMod N := (p.1,p.2)
def dbl (N a b : ℕ) (P : Point) (e : ℕ) : Point :=
  let x := P.1; let y := P.2
  let v := mul N (add N (add N (mul N 3 (mul N x x)) (mul N (mul N 2 a) x)) b) e
  let z := sub N (sub N (mul N v v) a) (mul N 2 x)
  (z,sub N (mul N v (sub N x z)) y)
def chord (N a : ℕ) (Q P : Point) (f : ℕ) : Point :=
  let l := mul N (sub N Q.2 P.2) f
  let z := sub N (sub N (sub N (mul N l l) a) P.1) Q.1
  (z,sub N (mul N l (sub N P.1 z)) P.2)
def curve (N a b : ℕ) (Q P : Point) (bit : Bool) : Except ℕ Point := do
  let e ← inverse N (mul N 2 P.2)
  let R := dbl N a b P e
  if !bit then return R
  let f ← inverse N (sub N Q.1 R.1)
  return chord N a Q R f

theorem bindMap {α β γ δ : Type} (j : α → γ) (k : β → δ) (E : Except ℕ α) (F : Except ℕ γ) (h : E.map j = F) (f : α → Except ℕ β) (g : γ → Except ℕ δ) (H : ∀ a, (f a).map k = g (j a)) : (E >>= f).map k = (F >>= g) := by
  subst F;cases E with | error => rfl | ok a => exact H a

theorem curveEq {N : ℕ} (hN : 1<N) (a b : ℕ) (Q P : Point) (bit : Bool) : (curve N a b Q P bit).map (pointCast N) = V7.curveStep (a:ZMod N) b (pointCast N Q) (pointCast N P) bit := by
  have hn : 0<N := by omega
  obtain ⟨u,v⟩ := Q;obtain ⟨x,y⟩ := P
  unfold curve V7.curveStep
  apply bindMap (fun n : ℕ => (n:ZMod N)) (pointCast N) _ _ (by simpa only [cast_mul,Nat.cast_ofNat,pointCast] using inverseEq hN (mul N 2 y))
  intro e
  cases bit with
  | false => apply congrArg Except.ok;simp [pointCast,dbl,cast_sub hn,pow_two]
  | true =>
    dsimp only [Bool.not_true,Bool.false_eq_true,ite_false,pointCast,Prod.fst,Prod.snd]
    apply bindMap (fun n : ℕ => (n:ZMod N)) (pointCast N) _ _ (by simpa [dbl,cast_sub hn,pow_two] using inverseEq hN (sub N u (dbl N a b (x,y) e).1))
    intro f;apply congrArg Except.ok;simp [pointCast,dbl,chord,cast_sub hn,pow_two]
end V7.GuardNat
