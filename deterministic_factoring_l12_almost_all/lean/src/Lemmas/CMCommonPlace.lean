import Mathlib
namespace V7
theorem cmCommonPlace {R B k : Type*} [CommRing R] [CommRing B] [Field k] [Algebra R B] [Algebra.IsIntegral R B] (hu : Function.Injective (algebraMap R B)) (f : R →+* k) (hf : Function.Surjective f) : ∃ (Q : Ideal B) (_ : Q.IsMaximal) (j : k →+* (B ⧸ Q)), j.comp f = (Ideal.Quotient.mk Q).comp (algebraMap R B) := by
  let _ : (RingHom.ker f).IsMaximal := RingHom.ker_isMaximal_of_surjective f hf
  obtain ⟨Q,hQ,hunder⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S:=B) (RingHom.ker f) (by rw [(RingHom.injective_iff_ker_eq_bot _).mp hu]; exact bot_le)
  let g := (Ideal.Quotient.mk Q).comp (algebraMap R B)
  have hg : RingHom.ker f ≤ RingHom.ker g := by
    intro x hx
    change (Ideal.Quotient.mk Q) ((algebraMap R B) x) = 0
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    change x ∈ Ideal.under R Q
    rwa [hunder]
  exact ⟨Q,hQ,f.liftOfSurjective hf ⟨g,hg⟩,f.liftOfSurjective_comp hf ⟨g,hg⟩⟩
end V7
