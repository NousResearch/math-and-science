import Lemmas.CuspRotatedSeries
open Polynomial UpperHalfPlane
namespace V7
noncomputable section
abbrev cuspDiscQ (z : ℍ) := Function.Periodic.qParam 1 z
def cuspDiscRing : Subring (ℍ → ℂ) where
  carrier := {f | ∃ A : PowerSeries R6, ∀ z : ℍ, (A,f z) ∈ cuspEvaluationPairs (cuspDiscQ z)}
  one_mem' := ⟨1,fun z => (cuspEvaluationPairs (cuspDiscQ z)).one_mem⟩
  zero_mem' := ⟨0,fun z => (cuspEvaluationPairs (cuspDiscQ z)).zero_mem⟩
  add_mem' := by
    rintro f g ⟨A,hA⟩ ⟨B,hB⟩; refine ⟨A+B,fun z => ?_⟩
    change ((A,f z)+(B,g z)) ∈ _; exact (cuspEvaluationPairs (cuspDiscQ z)).add_mem (hA z) (hB z)
  neg_mem' := by
    rintro f ⟨A,hA⟩; refine ⟨-A,fun z => ?_⟩; change -(A,f z) ∈ _; exact (cuspEvaluationPairs (cuspDiscQ z)).neg_mem (hA z)
  mul_mem' := by
    rintro f g ⟨A,hA⟩ ⟨B,hB⟩; refine ⟨A*B,fun z => ?_⟩
    change ((A,f z)*(B,g z)) ∈ _; exact (cuspEvaluationPairs (cuspDiscQ z)).mul_mem (hA z) (hB z)
abbrev cuspDiscEv (z : ℍ) : cuspDiscRing →+* ℂ := (Pi.evalRingHom _ z).comp cuspDiscRing.subtype
theorem cuspDiscMem {f : ℍ → ℂ} (c : ℕ → R6) (h : ∀ z : ℍ, HasSum (fun n => rc (c n) * cuspDiscQ z ^ n) (f z)) : f ∈ cuspDiscRing := by
  refine ⟨PowerSeries.mk c,fun z => ?_⟩
  change HasSum (fun n => (PowerSeries.map rc (PowerSeries.mk c)).coeff n * cuspDiscQ z ^ n) (f z)
  simpa only [PowerSeries.coeff_map,PowerSeries.coeff_mk] using h z
private theorem discSplit (p : ℕ) [NeZero p] (x : ℂ) (c : ℕ → ℂ) (a : ℂ) (h : HasSum (fun n => c n * x^n) a) : ∑ r : Fin p, (∑' m:ℕ, c (m*p+r.val)*(x^p)^m)*x^r.val = a := by
  let e : (Fin p × ℕ) ≃ ℕ := (Equiv.prodComm _ _).trans (Nat.divModEquiv p).symm
  let F : Fin p × ℕ := by exact (⟨0, Nat.pos_of_ne_zero (NeZero.ne p)⟩,0)
  let U : Fin p × ℕ → ℂ := fun kl => c (kl.2*p+kl.1.val) * x^(kl.2*p+kl.1.val)
  have he : HasSum U a := (e.hasSum_iff (f:=fun n => c n*x^n)).mpr h
  have H := he.summable.tsum_prod
  rw [tsum_fintype (fun r : Fin p => ∑' m:ℕ,U (r,m))] at H
  rw [← he.tsum_eq,H]
  apply Finset.sum_congr rfl; intro r _; rw [←tsum_mul_right]; congr 1; funext m; dsimp [U]; rw [pow_add,Nat.mul_comm m p,pow_mul];ring
/-- Residue-class polynomial over the ring of globally convergent integral disc functions. -/
theorem cuspDiscRemainder (p : ℕ) (hp : 0 < p) (c : ℕ → R6) (ζ : ℂ) (t : ℍ → ℂ) (a : ℍ → Fin p → ℂ) (hζ : IsPrimitiveRoot ζ p) (ht : ∀ z, t z ≠ 0) (hq : ∀ z, (t z)^p = cuspDiscQ z) (ha : ∀ z (i : Fin p), HasSum (fun n => rc (c n) * (ζ^i.val*t z)^n) (a z i)) : ∃ B : Polynomial cuspDiscRing, ∀ z (i : Fin p), B.eval₂ (cuspDiscEv z) (ζ^i.val*t z) = a z i := by
  have : NeZero p := ⟨hp.ne'⟩
  let b (r : Fin p) (z : ℍ) := ∑' m:ℕ, rc (c (m*p+r.val))*(cuspDiscQ z)^m
  have hb (r : Fin p) : b r ∈ cuspDiscRing := by
    apply cuspDiscMem (fun m => c (m*p+r.val)); intro z
    apply Summable.hasSum
    have H : Summable (fun n => rc (c n) * t z ^ n) := by simpa using (ha z ⟨0,hp⟩).summable
    let j (m : ℕ) := m*p+r.val
    have hi : Function.Injective j := fun u v h => Nat.eq_of_mul_eq_mul_right hp (Nat.add_right_cancel h)
    apply (summable_mul_right_iff (pow_ne_zero r.val (ht z))).mp
    apply (H.comp_injective hi).congr; intro m; dsimp [j]; rw [pow_add,Nat.mul_comm m p,pow_mul, hq z]; ring
  refine ⟨∑ r : Fin p, C (⟨b r,hb r⟩ : cuspDiscRing)*X^r.val,fun z i => ?_⟩
  have hh : (ζ^i.val*t z)^p = cuspDiscQ z := by rw [mul_pow,←pow_mul,Nat.mul_comm i.val p,pow_mul,hζ.pow_eq_one,one_pow,one_mul,hq z]
  have H := discSplit p (ζ^i.val*t z) (fun n => rc (c n)) _ (ha z i)
  rw [hh] at H
  simp only [eval₂_finsetSum,eval₂_mul,eval₂_C,eval₂_pow,eval₂_X]
  change ∑ r : Fin p, b r z * (ζ^i.val*t z)^r.val = a z i
  exact H
end
end V7
