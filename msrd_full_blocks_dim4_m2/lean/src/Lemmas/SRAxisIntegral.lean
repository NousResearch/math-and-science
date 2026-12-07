import Lemmas.SRCompleteSquare
import Lemmas.SRNormIntegral
open scoped Classical
noncomputable section
variable (F K : Type) [Field F] [Fintype F] [Field K] [Fintype K] [Algebra F K]
local notation "N" => Algebra.norm F (S:=K)
local notation "T" => Algebra.trace F K
local notation "σ" => FiniteField.frobeniusAlgHom F K
local notation "φ" => algebraMap F K
local notation "q" => (Fintype.card F : ℤ)

def srGaussFactor (k : F) (z : K) : ℤ := if k=0 then if z=0 then q^2 else 0 else -q

theorem srTraceUniform (z : K) (hz : z ≠ 0) (d : F) : ∑ x : K, srDelta F (d-T ((σ x)*z))=0 := by
  let f : K →+ F := ((T).comp ((LinearMap.mulRight F z).comp (σ).toLinearMap)).toAddMonoidHom
  have sur : Function.Surjective f := by
    intro y; obtain ⟨w,hw⟩ := Algebra.trace_surjective F K y
    obtain ⟨x,hx⟩ := Finite.surjective_of_injective (σ).injective (w/z)
    change σ x=w/z at hx
    exact ⟨x,by change T (σ x*z)=y; rw [hx,div_mul_cancel₀ _ hz,hw]⟩
  have he := Nat.card_congr (AddMonoidHom.fiberEquivKerOfSurjective sur d)
  have hk := AddSubgroup.card_ker_mul_card_of_surjective sur
  have card : (Finset.univ.filter fun x : K => f x=d).card * Fintype.card F = Fintype.card K := by
    rw [←Fintype.card_subtype,←Nat.card_eq_fintype_card,←Nat.card_eq_fintype_card,←Nat.card_eq_fintype_card]; exact he ▸ hk
  change (∑ x : K, srDelta F (d-f x))=0
  simp only [srDelta,sub_eq_zero,eq_comm (a:=d),Finset.sum_sub_distrib,Finset.sum_ite,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,mul_one,mul_zero,add_zero]; exact_mod_cast card

theorem srAxisIntegral (hd : Module.finrank F K=2) (k d : F) (c t : K) :
  (∑ x : K, srDelta F (k*N x - T ((σ x)*(c*t))+d)) = srGaussFactor F K k (c*t)*srDelta F (d-(N c/k)*N t) := by
  by_cases hk : k=0
  · subst k; by_cases h : c*t=0
    · have hK : Fintype.card K=Fintype.card F ^2 := by rw [Module.card_eq_pow_finrank (K:=F),hd]
      simp [srGaussFactor,h,hK]
    · simpa [srGaussFactor,h,sub_eq_add_neg,add_comm] using srTraceUniform F K (c*t) h d
  simp only [srGaussFactor,hk,ite_false]
  simp_rw [srCompleteSquare F K hd k hk,show ∀ x y z : F, x-y+z=x+(z-y) by intros; ring]
  exact ((Equiv.subRight ((c/φ k)*t)).sum_comp (fun x : K => srDelta F (k*N x+(d-N c/k*N t)))).trans (by simpa [hk] using srNormIntegral F K hd k (d-N c/k*N t))
