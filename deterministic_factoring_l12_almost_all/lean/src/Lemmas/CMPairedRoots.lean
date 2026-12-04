import Lemmas.CMSpecializeRoots
open Polynomial
namespace V7
private theorem cmEval {R B K : Type*} [CommRing R] [CommRing B] [CommRing K] (f : R →+* B) (e : B →+* K) (P : (R[X])[X]) (x y : B) : e (P.eval₂ (eval₂RingHom f x) y) = P.eval₂ (eval₂RingHom (e.comp f) (e x)) (e y) := by
  rw [hom_eval₂]
  congr 1
  apply RingHom.ext
  intro b
  exact b.hom_eval₂ f e x

theorem cmPairedRoots {R B K κ ι : Type*} [CommRing R] [CommRing B] [Field K] [Field κ] [Fintype ι] {p : ℕ} [Fact p.Prime] (u : R →+* B) (e : B →+* K) (he : Function.Injective e) (red : B →+* κ) (f : R →+* ZMod p) (j : ZMod p →+* κ) (hcomp : red.comp u = j.comp f) (F : R[X]) (P : (R[X])[X]) (x : ι → B) (hc : (∏ i : ι, (X-C (e (x i)))^2) ∣ F.map (e.comp u)) (hf : F.map f = -((X^p-X)^2)) (t : ℤ) (b₁ b₂ : B) (hbg : b₁*b₂=(p:B)) (hs : b₁+b₂=(t:B)) (hC : ∀ i (b:B), b=b₁ ∨ b=b₂ → P.eval₂ (eval₂RingHom (e.comp u) (e (x i))) ((e b)^2*(e (x i)*(e (x i)-1728)))=0) : ∃ z : ι → ZMod p, Function.Injective z ∧ ∀ i, P.eval₂ (eval₂RingHom f (z i)) ((t:ZMod p)^2*(z i*(z i-1728)))=0 := by
  obtain ⟨z,hzi,hz⟩ := cmSpecializeRoots u e he red f j hcomp F x hc hf
  have Hp : (p : κ) = 0 := by simpa only [map_natCast,map_zero] using congrArg j (ZMod.natCast_self p)
  have hbg' := congrArg red hbg
  rw [map_mul,map_natCast,Hp,mul_eq_zero] at hbg'
  have hs' := congrArg red hs
  rw [map_add,map_intCast] at hs'
  obtain ⟨b,hb,hbt⟩ : ∃ b : B, (b=b₁ ∨ b=b₂) ∧ red b = (t:κ) := by
    rcases hbg' with h|h
    · exact ⟨b₂,Or.inr rfl,by rw [h,zero_add] at hs'; exact hs'⟩
    · exact ⟨b₁,Or.inl rfl,by rw [h,add_zero] at hs'; exact hs'⟩
  refine ⟨z,hzi,fun i => j.injective ?_⟩
  have hu : P.eval₂ (eval₂RingHom u (x i)) (b^2*(x i*(x i-1728))) = 0 := by
    apply he
    rw [cmEval,map_zero,map_mul,map_pow,map_mul,map_sub,map_ofNat]; exact hC i b hb
  have H := congrArg red hu
  rw [cmEval,map_zero,hcomp,map_mul,map_pow,hbt,map_mul,map_sub,map_ofNat,←hz i] at H
  rw [cmEval,map_zero,map_mul,map_pow,map_intCast,map_mul,map_sub,map_ofNat]
  exact H
end V7
