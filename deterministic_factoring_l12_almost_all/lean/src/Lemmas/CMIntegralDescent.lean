import Lemmas.CMPairedRoots
import Lemmas.CMCommonPlace
open Polynomial
namespace V7
theorem cmIntegralDescent {R B K ι : Type*} [CommRing R] [CommRing B] [Field K] [Fintype ι] [Algebra R B] [Algebra.IsIntegral R B] {p : ℕ} [Fact p.Prime] (hinj : Function.Injective (algebraMap R B)) (e : B →+* K) (he : Function.Injective e) (f : R →+* ZMod p) (F : R[X]) (P : (R[X])[X]) (x : ι → B) (hc : (∏ i : ι,(X-C (e (x i)))^2) ∣ F.map (e.comp (algebraMap R B))) (hf : F.map f = -((X^p-X)^2)) (t : ℤ) (b₁ b₂ : B) (hb : b₁*b₂=(p:B)) (hs : b₁+b₂=(t:B)) (hC : ∀ i (b:B), b=b₁ ∨ b=b₂ → P.eval₂ (eval₂RingHom (e.comp (algebraMap R B)) (e (x i))) ((e b)^2*(e (x i)*(e (x i)-1728)))=0) : ∃ z : ι → ZMod p, Function.Injective z ∧ ∀ i, P.eval₂ (eval₂RingHom f (z i)) ((t:ZMod p)^2*(z i*(z i-1728)))=0 := by
  obtain ⟨Q,hQ,j,hj⟩ := cmCommonPlace (R:=R) (B:=B) hinj f (fun a => ⟨(a.val:ℕ),by simp⟩)
  let _ : Q.IsMaximal := hQ
  let _ : Field (B ⧸ Q) := Ideal.Quotient.field Q
  exact cmPairedRoots (algebraMap R B) e he (Ideal.Quotient.mk Q) f j hj.symm F P x hc hf t b₁ b₂ hb hs hC
end V7
