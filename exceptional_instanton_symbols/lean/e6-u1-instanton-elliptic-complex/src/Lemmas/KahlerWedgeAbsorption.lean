import Lemmas.AlbertTraceAssoc
import Lemmas.CubicSynthesis
namespace E6InstantonComplex
noncomputable section
private abbrev Rj (i : Fin 54) := reAlbert (eVec i)
private abbrev Ij (i : Fin 54) := imAlbert (eVec i)
/-- The Jordan multiplication and commutator terms of the real algebraic kernel lift. -/
private def fullLift (k i : Fin 54) : Form 2 := iJordanForm (jmul (Rj i) (Rj k)) + iJordanForm (jmul (Ij i) (Ij k)) + f4DerivForm (Rj k) (Ij i) - f4DerivForm (Ij k) (Rj i)
private theorem deriv_pairing (a b c d : Albert) : jinner (jderiv a b c) d = jinner (jmul b c) (jmul a d) - jinner (jmul a c) (jmul b d) := by
  change (innerL d) (unpackA (jmul a (jmul b c)) - unpackA (jmul b (jmul a c))) = _
  rw [map_sub]; change jinner (jmul a (jmul b c)) d - jinner (jmul b (jmul a c)) d = _
  rw [jprod_comm a (jmul b c),jprod_comm b (jmul a c),albertTraceAssoc (jmul b c) a d,albertTraceAssoc (jmul a c) b d]
private theorem alternation (w : Fin 54 → Form 2) (t : IncTuple 3) : (∑ i, wedge1 (eVec i) (w i)) t = w (t.1 0) ⟨t.1 ∘ (0:Fin 3).succAbove,t.2.comp (Fin.strictMono_succAbove _)⟩ - w (t.1 1) ⟨t.1 ∘ (1:Fin 3).succAbove,t.2.comp (Fin.strictMono_succAbove _)⟩ + w (t.1 2) ⟨t.1 ∘ (2:Fin 3).succAbove,t.2.comp (Fin.strictMono_succAbove _)⟩ := by
  simp [wedge1,eVec,Finset.sum_apply,Fin.sum_univ_three,Finset.sum_add_distrib,sub_eq_add_neg,ite_mul]
private def coeff (k a b c : Fin 54) : ℝ :=
  let J (x : Albert) := jinner (jmul x (Rj b)) (Ij c) - jinner (jmul x (Ij b)) (Rj c)
  let D (x y : Albert) := jinner (jderiv x y (Rj b)) (Rj c) + jinner (jderiv x y (Ij b)) (Ij c)
  J (jmul (Rj a) (Rj k)) + J (jmul (Ij a) (Ij k)) + D (Rj k) (Ij a) - D (Ij k) (Rj a)
private lemma coeff_alt (k a b c : Fin 54) : coeff k a b c - coeff k b a c + coeff k c a b = 0 := by
  simp only [coeff,deriv_pairing,albertTraceAssoc (jmul _ _) _ _]
  simp only [jprod_comm,jinner_comm]
  ring
private lemma fullLift_zero (k : Fin 54) : ∑ i, wedge1 (eVec i) (fullLift k i) = 0 := by
  ext t
  rw [alternation]
  exact coeff_alt k (t.1 0) (t.1 1) (t.1 2)
private lemma unitGram (i k : Fin 54) : jinner (Rj i) (Rj k) + jinner (Ij i) (Ij k) = if i=k then 1 else 0 := by
  have h : jinner (Rj i) (Rj k) + jinner (Ij i) (Ij k) = ∑ n : Fin 54, eVec i n * eVec k n := by
    rw [Fin.sum_univ_add (a:=27) (b:=27) (f:=fun n => eVec i n * eVec k n)]
    unfold Rj Ij reAlbert imAlbert
    rw [albertMetric,albertMetric]
    rfl
  rw [h]; simp [eVec, eq_comm]
private theorem traceless_jordan (a : Albert) : iJordanForm a - (jtrace a/3) • kahlerForm ∈ e6Subspace := by
  let r := jtrace a / 3
  let x := unpackA a - r • unpackA albertOne
  have hx : traceAC x = 0 := by dsimp only [x]; rw [map_sub,map_smul]; change jtrace a - r * jtrace albertOne = 0; simp [r,jtrace,albertOne]; ring
  have hw : jordanMap x ∈ e6Subspace := Submodule.subset_span (Or.inr ⟨packA x,hx,rfl⟩)
  change jordanMap (unpackA a) - r • jordanMap (unpackA albertOne) ∈ e6Subspace
  simpa only [x,map_sub,map_smul] using hw
private def central (k i : Fin 54) : Form 2 := if i=k then (2/3:ℝ) • kahlerForm else 0
private theorem reduced_mem (k i : Fin 54) : fullLift k i - central k i ∈ e6Subspace := by
  let A := jmul (Rj i) (Rj k); let B := jmul (Ij i) (Ij k)
  have t := unitGram i k
  change (1/2:ℝ)*jtrace A + (1/2:ℝ)*jtrace B = _ at t
  have hc : central k i = (jtrace A / 3 + jtrace B / 3) • kahlerForm := by
    by_cases h : i=k
    · simp only [central,h,if_true] at *; rw [show jtrace A/3 + jtrace B/3 = 2/3 by linarith]
    · simp only [central,if_neg h] at *; rw [show jtrace A/3 + jtrace B/3 = 0 by linarith,zero_smul]
  have D (a b : Albert) : f4DerivForm a b ∈ e6Subspace := Submodule.subset_span (Or.inl ⟨a,b,rfl⟩)
  have H := e6Subspace.sub_mem (e6Subspace.add_mem (e6Subspace.add_mem (traceless_jordan A) (traceless_jordan B)) (D (Rj k) (Ij i))) (D (Ij k) (Rj i))
  rw [hc,add_smul]; unfold fullLift; convert H using 1 <;> dsimp only [A,B] <;> abel
set_option maxRecDepth 8000 in
theorem kahlerWedgeAbsorption (k : Fin 54) : wedge1 (eVec k) kahlerForm ∈ (cubicSynthesis e6Subspace).range := by
  classical
  let u : Fin 54 → e6Subspace := fun i => ⟨fullLift k i - central k i,reduced_mem k i⟩
  have hu : cubicSynthesis e6Subspace u = -(2/3:ℝ) • wedge1 (eVec k) kahlerForm := by
    unfold cubicSynthesis; rw [LinearMap.sum_apply]
    change (∑ i, wedge1 (eVec i) (fullLift k i - central k i)) = _
    simp only [map_sub,Finset.sum_sub_distrib,fullLift_zero,zero_sub]
    have he : ∑ i, wedge1 (eVec i) (central k i) = (2/3:ℝ) • wedge1 (eVec k) kahlerForm := by simp [central,apply_ite]
    rw [he,neg_smul]
  refine ⟨(-3/2 : ℝ) • u,?_⟩
  rw [map_smul,hu,smul_smul]; norm_num
end
end E6InstantonComplex
