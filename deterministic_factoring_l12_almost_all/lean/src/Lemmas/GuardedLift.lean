import Lemmas.GuardedDoubling
namespace V7
open WeierstrassCurve.Affine
variable {R F : Type*} [CommRing R] [Field F]
def coordRep (f : R →+* F) (a b : R) (P : R×R) (T : (markedWE (f a) (f b)).Point) : Prop := ∃ h, Point.some (f P.1) (f P.2) h = T
private theorem rep_mk (f : R →+* F) {a b : R} {P : R×R} {x y : F} (h : (markedWE (f a) (f b)).Nonsingular x y) (hx : f P.1=x) (hy : f P.2=y) : coordRep f a b P (Point.some x y h) := by subst x y;exact ⟨_,rfl⟩
variable [DecidableEq F]
theorem guardedLiftDouble (f : R →+* F) {a b x y e : R} {T : (markedWE (f a) (f b)).Point} (H : coordRep f a b (x,y) T) (hi : f (2*y)*f e=1) :
  let v := (3*x^2+2*a*x+b)*e; let z := v^2-a-2*x; coordRep f a b (z,v*(x-z)-y) (T+T) := by
  obtain ⟨H,rfl⟩ := H
  let W := markedWE (f a) (f b)
  have hden : 2*f y ≠ 0 := by simpa only [map_mul,map_ofNat] using left_ne_zero_of_mul_eq_one hi
  have hy : f y ≠ W.negY (f x) (f y) := by simp only [W,negY,zero_mul,sub_zero]; intro h; exact hden (by linear_combination h)
  dsimp only [Prod.fst,Prod.snd]
  rw [Point.add_of_Y_ne hy]
  apply rep_mk
  all_goals simp only [map_mul,map_add,map_sub,map_pow,map_ofNat,addY,negY,negAddY,addX,slope_of_Y_ne rfl hy,div_eq_mul_inv]
  all_goals have hv : f e = (f y + f y)⁻¹ := eq_inv_of_mul_eq_one_left (by rw [mul_comm];simpa only [two_mul,map_add] using hi)
  all_goals rw [hv];ring
 theorem guardedLiftAdd (f : R →+* F) {a b x y z w e : R} {P Q : (markedWE (f a) (f b)).Point} (hP : coordRep f a b (z,w) P) (hQ : coordRep f a b (x,y) Q) (hi : f (x-z)*f e=1) :
    let l := (y-w)*e; let h := l^2-a-z-x; coordRep f a b (h,l*(z-h)-w) (P+Q) := by
  obtain ⟨H,rfl⟩ := hP; obtain ⟨K,rfl⟩ := hQ
  have hx : f z ≠ f x := (sub_ne_zero.mp (by simpa using left_ne_zero_of_mul_eq_one hi)).symm
  dsimp only [Prod.fst,Prod.snd]
  rw [Point.add_of_X_ne hx]
  apply rep_mk
  all_goals have hv : (f z-f x)⁻¹ = -(f e) := by
              have he : f e = (f x-f z)⁻¹ := eq_inv_of_mul_eq_one_left (by rw [mul_comm]; simpa using hi)
              rw [he, ←inv_neg];congr 1;ring
  all_goals simp only [map_mul,map_sub,map_pow,addY,negY,negAddY,addX,zero_mul,add_zero,sub_zero,slope_of_X_ne hx,div_eq_mul_inv]
  all_goals rw [hv];ring
end V7
