import Lemmas.GuardedKernel
namespace V7
open WeierstrassCurve.Affine
def certP (p : ℕ) [Fact p.Prime] (a b x y : ZMod p) : Prop := ∃ (H : (markedWE a b).Nonsingular x y) (h : ℕ), h∈window p ∧ Odd (h/2) ∧ (h/2) • Point.some _ _ H=0
def certQ (q : ℕ) [Fact q.Prime] (a b x y : ZMod q) : Prop := ∃ K : (markedWE a b).Nonsingular x y, ¬Even (Point.some _ _ K)
private theorem qinit {q : ℕ} [Fact q.Prime] (s a j u : ZMod q) (hj : j≠0) (hs : ¬IsSquare s) : let x := s*j^2;let y := s*j*u;let b := s*u^2-x^2-a*x; 2*y ≠0 → certQ q a b x y := by
  let x := s*j^2;let y := s*j*u;let b := s*u^2-x^2-a*x
  change 2*y ≠ 0 → ∃ K : (markedWE a b).Nonsingular x y, ¬Even (Point.some _ _ K)
  intro hny
  have K : (markedWE a b).Nonsingular x y := by
    apply (nonsingular_iff x y).mpr;constructor
    · apply (equation_iff x y).mpr;dsimp [x,y,b,markedWE];ring
    · right;simp only [zero_mul,sub_zero];intro e;exact hny (by linear_combination e)
  refine ⟨K,?_⟩
  rintro ⟨P,hP⟩
  obtain ⟨t,ht⟩ := guardedDoubleSquare _ _ _ _ P K hP.symm
  apply hs; refine ⟨t/j,?_⟩; rw [div_mul_div_comm]; apply (eq_div_iff (mul_ne_zero hj hj)).mpr; dsimp [x] at ht;linear_combination ht
 theorem guardedInitialData {N p q : ℕ} [Fact p.Prime] [Fact q.Prime] (hp : p∣N) (hq : q∣N) (ho : 2<p) (hpq : p<q) (s a j u : ℕ) (hs : 0<s ∧ s<p) (hj : 0<j ∧ j<p) (hsp : IsSquare (s : ZMod p)) (hsq : ¬IsSquare (s : ZMod q)) (hu : (u : ZMod p) ∈ targetCell p a s j) :
  let S : ZMod N := s; let A : ZMod N := a
  let x := S*(j:ZMod N)^2; let y := S*(j:ZMod N)*(u:ZMod N);let b := S*(u:ZMod N)^2-x^2-A*x
  red hp x ≠ 0 ∧ red hp (2*y) ≠ 0 ∧ red hp b ≠ 0 ∧ red hp (A^2-4*b) ≠ 0 ∧ certP p (red hp A) (red hp b) (red hp x) (red hp y) ∧ (red hq (2*y) ≠ 0 → certQ q (red hq A) (red hq b) (red hq x) (red hq y)) := by
  have snz := (ZMod.natCast_eq_zero_iff s p).not.mpr (Nat.not_dvd_of_pos_of_lt hs.1 hs.2)
  have jnz := (ZMod.natCast_eq_zero_iff j p).not.mpr (Nat.not_dvd_of_pos_of_lt hj.1 hj.2)
  have jq := (ZMod.natCast_eq_zero_iff j q).not.mpr (Nat.not_dvd_of_pos_of_lt hj.1 (hj.2.trans hpq))
  dsimp only
  simp only [red,map_mul,map_sub,map_pow,map_natCast,map_ofNat]
  obtain ⟨hx,hy,hb,hd,H,h,hh,hm,hk⟩ := guardedTargetData ho (a:ZMod p) s j u snz jnz hsp hu
  exact ⟨hx,hy,hb,hd,⟨H,h,hh,hm,hk⟩,qinit _ _ _ _ jq hsq⟩
end V7
