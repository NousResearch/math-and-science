import Lemmas.LambertCoordinate
import Lemmas.CMCommonPlace
import Lemmas.CMPairedRoots
open Polynomial
namespace V7
noncomputable section
local instance alg : Algebra R6 ℂ := rc.toAlgebra
private abbrev CMIntegers : Type := integralClosure R6 ℂ
private lemma cmRcInj : Function.Injective rc := by
  apply IsLocalization.injective_of_map_algebraMap_zero (M:=Submonoid.powers (6:ℤ)) R6
  intro x hx
  rw [eq_intCast (algebraMap ℤ R6),map_intCast,Int.cast_eq_zero] at hx
  simp [hx]
private lemma cmQuadratic (p : ℕ) (t : ℤ) (b c : ℂ) (hs : b+c=t) (hp : b*c=p) : IsIntegral R6 b := by
  refine ⟨X^2 + (C (p:R6) - C (t:R6)*X),monic_X_pow_add ?_,?_⟩
  · apply lt_of_le_of_lt (degree_sub_le _ _)
    apply max_lt <;> compute_degree <;> decide
  · rw [eval₂_add,eval₂_pow,eval₂_X,eval₂_sub,eval₂_C,eval₂_mul,eval₂_C,eval₂_X,map_intCast,map_natCast]
    linear_combination b*hs - hp
private lemma cmIntegralRoot {ι : Type*} [Fintype ι] (F : R6[X]) (hm : (-F).Monic) (v : ι → ℂ) (hc : (∏ i : ι,(X-C (v i))^2) ∣ F.map rc) (i:ι) : IsIntegral R6 (v i) := by
  have hroot : ((X - C (v i))^2 : ℂ[X]).IsRoot (v i) := by simp [IsRoot.def]
  have hd : (X-C (v i))^2 ∣ ∏ a : ι, (X-C (v a))^2 := Finset.dvd_prod_of_mem (fun a : ι => (X-C (v a))^2) (Finset.mem_univ i)
  have he := hroot.dvd (hd.trans hc)
  refine ⟨-F,hm,?_⟩
  rw [eval₂_neg,neg_eq_zero]
  exact (eval_map rc (v i)).symm.trans he
private theorem cmDesc {R B K ι : Type*} [CommRing R] [CommRing B] [Field K] [Fintype ι] [Algebra R B] [Algebra.IsIntegral R B] {p : ℕ} [Fact p.Prime] (hinj : Function.Injective (algebraMap R B)) (e : B →+* K) (he : Function.Injective e) (f : R →+* ZMod p) (F : R[X]) (P : (R[X])[X]) (x : ι → B) (hc : (∏ i : ι,(X-C (e (x i)))^2) ∣ F.map (e.comp (algebraMap R B))) (hf : F.map f = -((X^p-X)^2)) (t : ℤ) (b₁ b₂ : B) (hb : b₁*b₂=(p:B)) (hs : b₁+b₂=(t:B)) (hC : ∀ i (b:B), b=b₁ ∨ b=b₂ → P.eval₂ (eval₂RingHom (e.comp (algebraMap R B)) (e (x i))) ((e b)^2*(e (x i)*(e (x i)-1728)))=0) : ∃ z : ι → ZMod p, Function.Injective z ∧ ∀ i, P.eval₂ (eval₂RingHom f (z i)) ((t:ZMod p)^2*(z i*(z i-1728)))=0 := by
  obtain ⟨Q,hQ,j,hj⟩ := cmCommonPlace (R:=R) (B:=B) hinj f (fun a => ⟨(a.val:ℕ),by simp⟩)
  let _ : Q.IsMaximal := hQ
  let _ : Field (B ⧸ Q) := Ideal.Quotient.field Q
  exact cmPairedRoots (algebraMap R B) e he (Ideal.Quotient.mk Q) f j hj.symm F P x hc hf t b₁ b₂ hb hs hC

theorem cmComplexReduction {p : ℕ} [Fact p.Prime] {ι : Type*} [Fintype ι] (f : R6 →+* ZMod p) (F : R6[X]) (P : (R6[X])[X]) (hm : (-F).Monic) (hf : F.map f = -((X^p-X)^2)) (v : ι → ℂ) (hc : (∏ i : ι,(X-C (v i))^2) ∣ F.map rc) (t : ℤ) (β γ : ℂ) (hbg : β*γ = p) (hs : β+γ=t) (hC : ∀ (i : ι) (b : ℂ), b=β ∨ b=γ → P.eval₂ (eval₂RingHom rc (v i)) (b^2*(v i*(v i-1728)))=0) : ∃ z : ι → ZMod p, Function.Injective z ∧ ∀ i, P.eval₂ (eval₂RingHom f (z i)) ((t:ZMod p)^2*(z i*(z i-1728)))=0 := by
  let u := algebraMap R6 CMIntegers
  let e : CMIntegers →+* ℂ := (integralClosure R6 ℂ).val.toRingHom
  have heu : e.comp u = rc := rfl
  have hui : Function.Injective u := fun x y h => cmRcInj (congrArg e h)
  let x (i:ι) : CMIntegers := ⟨v i, cmIntegralRoot F hm v hc i⟩
  let b₁ : CMIntegers := ⟨β,cmQuadratic p t β γ hs hbg⟩
  let b₂ : CMIntegers := ⟨γ,cmQuadratic p t γ β ((add_comm ..).trans hs) ((mul_comm ..).trans hbg)⟩
  have eb (i : ι) : e (x i) = v i := rfl
  have hb₁ : b₁*b₂=(p:CMIntegers) := Subtype.ext hbg
  have hb₂ : b₁+b₂=(t:CMIntegers) := Subtype.ext hs
  refine cmDesc (B:=CMIntegers) (R:=R6) (K:=ℂ) hui e (show Function.Injective e from Subtype.val_injective) f F P x ?_ hf t b₁ b₂ hb₁ hb₂ ?_
  · change _ ∣ F.map (e.comp u); simpa only [heu,eb] using hc
  · intro i b hb
    change P.eval₂ (eval₂RingHom (e.comp u) _) _ = 0
    simp only [heu,eb]
    exact hC i (e b) (hb.imp (congrArg e) (congrArg e))
end
end V7
