import Lemmas.StackDivisionGCD
import Lemmas.GuardedKernel
namespace V7.GuardNat
structure Reg where
  a : ℕ
  b : ℕ
  u : ℕ
  v : ℕ
  deriving DecidableEq

def step (N : ℕ) (s : Reg) : Reg := if s.b=0 then s else
  ⟨s.b,s.a % s.b,s.v,(s.u+N-((s.a / s.b)*s.v)%N)%N⟩
def iter (N : ℕ) : ℕ → Reg → Reg
  | 0,s => s
  | i+1,s => iter N i (step N (step N s))
structure Inv (N : ℕ) (x : ZMod N) (s : Reg) : Prop where
  ha : s.a ≤ N
  hb : s.b ≤ N
  hu : s.u < N
  hv : s.v < N
  au : x*s.u = s.a
  bv : x*s.v = s.b
  gcd : Nat.gcd s.a s.b = Nat.gcd N x.val

theorem stepInv {N : ℕ} (hN : 0<N) {x : ZMod N} {s : Reg} (h : Inv N x s) : Inv N x (step N s) := by
  by_cases hz : s.b=0
  · simpa [step,hz] using h
  have hr := Nat.mod_lt s.a (Nat.pos_of_ne_zero hz)
  have hv := Nat.mod_lt (s.a/s.b*s.v) hN
  unfold step;rw [ite_eq_right hz];constructor
  · exact h.hb
  · exact hr.le.trans h.hb
  · exact h.bv |> fun _ => h.hv
  · exact Nat.mod_lt _ hN
  · exact h.bv
  · dsimp
    rw [ZMod.natCast_mod,Nat.cast_sub (by omega),ZMod.natCast_mod,Nat.cast_mul,Nat.cast_add,ZMod.natCast_self,add_zero,mul_sub,h.au,show x*((s.a/s.b:ℕ)*s.v)=((s.a/s.b:ℕ):ZMod N)*(x*s.v) by ring,h.bv]
    have he := congrArg (fun n : ℕ => (n:ZMod N)) (Nat.mod_add_div s.a s.b)
    push_cast at he;linear_combination he.symm
  · dsimp;rw [Nat.gcd_comm s.b,←Nat.gcd_rec s.b s.a,Nat.gcd_comm s.b];exact h.gcd

theorem iterInv {N : ℕ} (hN : 0<N) {x : ZMod N} (k : ℕ) (s : Reg) (h : Inv N x s) : Inv N x (iter N k s) := by
  induction k generalizing s with
  | zero => exact h
  | succ k ih => exact ih _ (stepInv hN (stepInv hN h))

theorem iterZero (N k : ℕ) (s : Reg) (hk : s.b.size≤k) : (iter N k s).b=0 := by
  induction k generalizing s with
  | zero => change s.b=0;exact Nat.eq_zero_of_not_pos (by intro hp; have := Nat.size_pos.mpr hp;omega)
  | succ k ih =>
    apply ih
    by_cases hz : s.b=0
    · simp [step,hz]
    · have hlt := Nat.mod_lt s.a (Nat.pos_of_ne_zero hz)
      by_cases hr : s.a%s.b=0
      · simp [step,hz,hr]
      · have := Block.Division.halfSize (Nat.pos_of_ne_zero hr) hlt
        simpa [step,hz,hr] using (show (s.b%(s.a%s.b)).size ≤ k by omega)

def answer (N : ℕ) (s : Reg) : Except ℕ (ZMod N) := if s.a=1 then .ok s.u else .error (if s.a<N then s.a else 0)
theorem guardRefines {N : ℕ} (hN : 1<N) (x : ZMod N) : let s := iter N N.size ⟨N,x.val,0,1⟩; s.a≤N ∧ s.b=0 ∧ s.u<N ∧ s.v<N ∧ answer N s=V7.guard x := by
  have : NeZero N := ⟨by omega⟩
  let init : Reg := ⟨N,x.val,0,1⟩
  let s := iter N N.size init
  have initInv : Inv N x init := ⟨le_rfl,(ZMod.val_lt x).le,by dsimp [init];omega,hN,by simp [init],by simp [init],rfl⟩
  have I := iterInv (by omega : 0<N) N.size init initInv
  have Z : s.b=0 := iterZero N _ _ (Nat.size_le_size (ZMod.val_lt x).le)
  have G := I.gcd;change Nat.gcd s.a s.b = _ at G;rw [Z,Nat.gcd_zero_right] at G
  refine ⟨I.ha,Z,I.hu,I.hv,?_⟩
  change answer N s = V7.guard x
  by_cases e : s.a=1
  · have g1 := G.symm.trans e
    simp only [answer,V7.guard,e,g1,ite_true,Except.ok.injEq]
    have H := I.au;change x*s.u=(s.a:ZMod N) at H;rw [e,Nat.cast_one] at H
    have Hi := ZMod.mul_inv_eq_gcd x;rw [Nat.gcd_comm,g1,Nat.cast_one] at Hi
    calc (s.u:ZMod N) = s.u*(x*x⁻¹) := by rw [Hi,mul_one]
         _ = (x*s.u)*x⁻¹ := by ring
         _ = _ := by rw [H,one_mul]
  · have g1 : Nat.gcd N x.val≠1 := by rwa [←G]
    simp only [answer,V7.guard,ite_eq_right g1,G]
end V7.GuardNat
