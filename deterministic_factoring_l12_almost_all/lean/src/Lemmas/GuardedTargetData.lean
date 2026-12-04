import Lemmas.GuardedHalfConstruction
import Lemmas.GuardedMarkedOrder
namespace V7
open WeierstrassCurve.Affine
/-- An odd annihilator rules out an affine point with zero doubling denominator. -/
theorem guardedOddY {F : Type*} [Field F] [DecidableEq F] {a b x y : F} {h : (markedWE a b).Nonsingular x y} {m : ℕ} (hm : Odd m) (hkill : m • (Point.some x y h) = 0) : 2*y ≠ 0 := by
  intro e
  have hn : y = (markedWE a b).negY x y := by simp only [negY,zero_mul,sub_zero];linear_combination e
  have hd := Point.add_of_Y_eq (h₁ := h) (h₂ := h) rfl hn
  obtain ⟨k,rfl⟩ := hm
  rw [add_nsmul,one_nsmul,mul_nsmul,two_nsmul,hd,nsmul_zero,zero_add] at hkill
  exact Point.some_ne_zero h hkill
 theorem guardedHalfKill {G : Type*} [AddCommGroup G] {P : G} {h : ℕ} (hh : Nat.card G=h) (hmod : h%4=2) (he : Even P) : (h/2) • P=0 := by
  obtain ⟨Q,rfl⟩ := he
  rw [← two_nsmul,←mul_nsmul,show 2*(h/2)=h by omega,← hh]
  exact addOrderOf_dvd_iff_nsmul_eq_zero.mp (addOrderOf_dvd_natCard Q)
 theorem guardedBits {r : ℕ} (hr : r ≠ 0) : r.bits.reverse.tail.foldl (fun k b => Nat.bit b k) 1 = r := by
  induction r using Nat.binaryRecFromOne with
  | zero => contradiction
  | one => rfl
  | bit b n hn ih =>
    rw [Nat.bits_append_bit n b (fun e => (hn e).elim),List.reverse_cons,List.tail_append_of_ne_nil, List.foldl_append]
    · rw [ih hn];rfl
    · rw [List.reverse_ne_nil_iff]; intro e
      induction n using Nat.binaryRec' with
      | zero => contradiction
      | bit b n h ih => rw [Nat.bits_append_bit n b h] at e; cases e
/-- A target cell supplies the complete local p-side certificate, including all four pre-guards. -/
theorem guardedTargetData {p : ℕ} [Fact p.Prime] (ho : 2 < p) (a s : ZMod p) (j : ℕ) (u : ZMod p) (hs : s ≠ 0) (hj : (j : ZMod p) ≠ 0) (hsp : IsSquare s) (hu : u ∈ targetCell p a s j) :
  let x := s*(j:ZMod p)^2; let y := s*(j:ZMod p)*u; let b := s*u^2-x^2-a*x
  x ≠ 0 ∧ 2*y ≠ 0 ∧ b ≠ 0 ∧ a^2-4*b ≠ 0 ∧ ∃ (H : (markedWE a b).Nonsingular x y) (h : ℕ), h ∈ window p ∧ Odd (h/2) ∧ (h/2) • Point.some x y H = 0 := by
  classical
  dsimp only
  let x := s*(j:ZMod p)^2; let y := s*(j:ZMod p)*u; let b := s*u^2-x^2-a*x
  have hf : b ∈ fiber p a := (Finset.mem_filter.mp (show u ∈ Finset.univ.filter _ from hu)).2
  obtain ⟨hb,hD,h,hh,hm⟩ := (Finset.mem_filter.mp (show b ∈ Finset.univ.filter _ from hf)).2
  have hx : x ≠ 0 := mul_ne_zero hs (pow_ne_zero _ hj)
  have heq : y^2 = x^3+a*x^2+b*x := by dsimp [b,y,x]; ring
  have hD0 : a^2-4*b ≠ 0 := fun e => hD (e ▸ IsSquare.zero)
  have h2 : (2:ZMod p) ≠ 0 := by intro e; have h := (ZMod.natCast_eq_zero_iff 2 p).mp e;have := Nat.le_of_dvd (by decide : 0<2) h;omega
  have hy : y ≠ 0 := by
    intro ey
    have eQ : x^2+a*x+b=0 := by apply (mul_eq_zero.mp (show x*(x^2+a*x+b)=0 by rw [←show x^3+a*x^2+b*x=x*(x^2+a*x+b) by ring,←heq,ey];simp)).resolve_left hx
    exact hD ⟨a+2*x, by linear_combination -4*eQ⟩
  have H : (markedWE a b).Nonsingular x y := (nonsingular_iff x y).mpr ⟨(equation_iff x y).mpr (by simpa using heq), Or.inr (by simp only [zero_mul,sub_zero];intro e;exact mul_ne_zero h2 hy (by linear_combination e))⟩
  have hcard : Nat.card (markedWE a b).Point = h := by exact_mod_cast (guardedMarkedOrder ho a b hb hD0).trans hm
  have hmod := (Finset.mem_filter.mp (show h ∈ (Finset.range (2*p+2)).filter _ from hh)).2.1
  have he := guardedHalfConstruction h2 hb hD hx (hsp.mul (IsSquare.sq _)) H
  exact ⟨hx,mul_ne_zero h2 hy,hb,hD0,H,h,hh,⟨h/4,by omega⟩,guardedHalfKill hcard hmod he⟩
end V7
