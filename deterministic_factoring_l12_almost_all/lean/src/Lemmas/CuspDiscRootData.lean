import Lemmas.CuspDiscRemainder
import Lemmas.CuspFourierBranchParameters
import Lemmas.CuspFourierPairExpand
open Polynomial UpperHalfPlane ModularForm
namespace V7
noncomputable section
private def rot (p : ℕ) := Complex.exp (2 * Real.pi * Complex.I / p)
private def tt (p : ℕ) (z : ℍ) := Complex.exp (2 * Real.pi * Complex.I * z / p)
private theorem power_tt {p : ℕ} (hp : 0<p) (z : ℍ) : tt p z ^ p = cuspDiscQ z := by
  have hn : (p:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  simp only [tt,cuspDiscQ,Function.Periodic.qParam,Complex.ofReal_one,div_one,←Complex.exp_nat_mul]
  congr 1; field_simp
private theorem q_cast {p : ℕ} (hp : 0<p) (i : Fin p) (z : ℍ) : cuspDiscQ (cuspBranchH hp i.castSucc z) = rot p ^ i.val * tt p z := by
  have hn : (p:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  simp only [cuspDiscQ,Function.Periodic.qParam,cuspBHCast,Complex.ofReal_one,div_one,rot,tt,←Complex.exp_nat_mul,←Complex.exp_add]
  congr 1; field_simp; ring
private abbrev ga (p : ℕ) (i : Fin (p+1)) (z : ℍ) := g (aa (branch p i z)) (bb (branch p i z))
private lemma frac (p : ℕ) (hp : 0 < p) : ∃ B : Polynomial cuspDiscRing, ∀ z (i : Fin p), B.eval₂ (cuspDiscEv z) (rot p^i.val*tt p z) = cuspDiscQ z * ga p i.castSucc z := by
  obtain ⟨j,cg,cw,hs⟩ := cuspNormalizedBranchSeries
  have hζ : IsPrimitiveRoot (rot p) p := Complex.isPrimitiveRoot_exp p hp.ne'
  let a (z : ℍ) (i : Fin p) := (rot p^i.val*tt p z) * ga p i.castSucc z
  have hc (z : ℍ) (i : Fin p) : HasSum (fun n => rc (cg n) * (rot p^i.val*tt p z)^n) (a z i) := by
    change HasSum _ ((rot p^i.val*tt p z)*ga p i.castSucc z)
    rw [←q_cast hp i z]; exact (hs (cuspBranchH hp i.castSucc z)).2.1
  obtain ⟨B,hB⟩ := cuspDiscRemainder p hp cg (rot p) (tt p) a hζ (fun _ => Complex.exp_ne_zero _) (power_tt hp) hc
  refine ⟨X^(p-1)*B,fun z i => ?_⟩
  rw [eval₂_mul,eval₂_pow,eval₂_X,hB]; dsimp only [a]; rw [←mul_assoc,pow_sub_one_mul hp.ne']
  rw [mul_pow,pow_right_comm (rot p) i.val p,hζ.pow_eq_one,one_pow,one_mul,power_tt hp]
private lemma exc (p : ℕ) (hp : 0 < p) : ∃ E : cuspDiscRing, ∀ z, cuspDiscEv z E = cuspDiscQ z ^ p * ga p (Fin.last p) z := by
  obtain ⟨j,cg,cw,hs⟩ := cuspNormalizedBranchSeries
  let eF : ℍ → ℂ := fun z => cuspDiscQ z^p * ga p (Fin.last p) z
  have hE : eF ∈ cuspDiscRing := by
    refine ⟨PowerSeries.expand p hp.ne' (PowerSeries.mk cg),fun z => ?_⟩
    exact cuspFourierPairExpand (q:=cuspDiscQ z) hp.ne' (cuspFourierPairMk cg (by
      have hh : cuspDiscQ (cuspBranchH hp (Fin.last p) z) = cuspDiscQ z ^ p := (cuspFourierBranchParameters p hp z).choose_spec.choose_spec.2.2.2.2
      change HasSum _ (cuspDiscQ z^p * ga p (Fin.last p) z)
      rw [←hh]; exact (hs (cuspBranchH hp (Fin.last p) z)).2.1))
  exact ⟨⟨eF,hE⟩,fun z => rfl⟩
theorem cuspDiscRootData (p : ℕ) (hp : 0 < p) : ∃ (q W E U : cuspDiscRing) (B : Polynomial cuspDiscRing) (ζ : ℂ) (t : ℍ → ℂ), IsPrimitiveRoot ζ p ∧ (∀ z, t z ≠ 0) ∧ (∀ z, (t z)^p = cuspDiscQ z) ∧ (∀ z, cuspDiscEv z q = cuspDiscQ z) ∧ (∀ z, cuspDiscEv z W = cuspDiscQ z*w (aa z) (bb z)) ∧ (∀ z, cuspDiscEv z E = cuspDiscQ z^p * g (aa (branch p (Fin.last p) z)) (bb (branch p (Fin.last p) z))) ∧ (∀ z, cuspDiscEv z U * cuspDiscQ z = discriminant z) ∧ ∀ z (i : Fin p), B.eval₂ (cuspDiscEv z) (ζ^i.val*t z) = cuspDiscQ z * g (aa (branch p i.castSucc z)) (bb (branch p i.castSucc z)) := by
  obtain ⟨B,hB⟩ := frac p hp
  obtain ⟨E,hE⟩ := exc p hp
  have hQ : cuspDiscQ ∈ cuspDiscRing := ⟨PowerSeries.X,fun z => cuspFourierPairX (cuspDiscQ z)⟩
  obtain ⟨j,cg,cw,hs⟩ := cuspNormalizedBranchSeries
  let wF : ℍ → ℂ := fun z => cuspDiscQ z * w (aa z) (bb z)
  have hW : wF ∈ cuspDiscRing := by apply cuspDiscMem cw; exact fun z => (hs z).2.2
  let uF : ℍ → ℂ := fun z => discriminant z / cuspDiscQ z
  have hU : uF ∈ cuspDiscRing := by
    obtain ⟨u,_,hu⟩ := cuspNormalizedDeltaSeries
    obtain ⟨d,hd⟩ := cuspRangeSeries (↑u)
    apply cuspDiscMem d; intro z; simp only [hd]; exact (hu z).1
  refine ⟨⟨cuspDiscQ,hQ⟩,⟨wF,hW⟩,E,⟨uF,hU⟩,B,rot p,tt p,Complex.isPrimitiveRoot_exp p hp.ne',fun _ => Complex.exp_ne_zero _,power_tt hp,fun _ => rfl,fun _ => rfl,hE,?_,hB⟩
  intro z; change discriminant z / cuspDiscQ z * cuspDiscQ z = discriminant z; exact div_mul_cancel₀ _ (Function.Periodic.qParam_ne_zero _)
end
end V7
