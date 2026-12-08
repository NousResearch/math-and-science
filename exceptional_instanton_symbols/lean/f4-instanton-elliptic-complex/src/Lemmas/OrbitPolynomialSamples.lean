import Mathlib
open Polynomial
namespace F4InstantonComplex
/-- Finite sums of fixed vectors with scalar polynomial coefficients of bounded degree. -/
inductive OrbitPoly (E : Type*) [AddCommGroup E] [Module ℝ E] (n : ℕ) : (ℝ → E) → Prop
  | term (P : Polynomial ℝ) (hp : P.natDegree ≤ n) (v : E) : OrbitPoly E n (fun z => P.eval z • v)
  | add {f g} : OrbitPoly E n f → OrbitPoly E n g → OrbitPoly E n (fun z => f z + g z)
namespace OrbitPoly
variable {E F W : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F] [AddCommGroup W] [Module ℝ W]
lemma linear {n f} (h : OrbitPoly E n f) (L : E →ₗ[ℝ] F) : OrbitPoly F n (fun z => L (f z)) := by
  induction h with
  | term P hp v => simpa only [map_smul] using (OrbitPoly.term P hp (L v))
  | add _ _ h₁ h₂ => simpa only [map_add] using h₁.add h₂
lemma bilinear {n m f g} (h : OrbitPoly E n f) (k : OrbitPoly F m g) (B : E →ₗ[ℝ] F →ₗ[ℝ] W) : OrbitPoly W (n+m) (fun z => B (f z) (g z)) := by
  induction h with
  | term P hp v =>
    induction k with
    | term Q hq w => simpa only [eval_mul, map_smul, LinearMap.smul_apply, smul_smul,mul_comm] using (OrbitPoly.term (P*Q) ((natDegree_mul_le.trans (Nat.add_le_add hp hq))) (B v w))
    | add _ _ ih₁ ih₂ => simpa only [map_add,LinearMap.add_apply] using ih₁.add ih₂
  | add _ _ ih₁ ih₂ => simpa only [map_add,LinearMap.add_apply] using ih₁.add ih₂
lemma coord {n f} (h : OrbitPoly E n f) (L : E →ₗ[ℝ] ℝ) : ∃ P : Polynomial ℝ, P.natDegree ≤ n ∧ ∀ z, P.eval z = L (f z) := by
  induction h with
  | term P hp v =>
    refine ⟨P*C (L v), ?_, fun z => by simp⟩
    exact (natDegree_mul_le.trans (by simpa using hp))
  | add _ _ ih₁ ih₂ =>
    obtain ⟨P,hP,h₁⟩ := ih₁; obtain ⟨Q,hQ,h₂⟩ := ih₂
    exact ⟨P+Q,natDegree_add_le_of_degree_le hP hQ,fun z => by simp [h₁,h₂]⟩
end OrbitPoly
theorem orbit_polynomial_samples {E ι : Type*} [AddCommGroup E] [Module ℝ E] (b : Module.Basis ι ℝ E) {n : ℕ} {f g : ℝ → E} (hf : OrbitPoly E n f) (hg : OrbitPoly E n g) (he : ∀ t : Fin (n+1), f (t.val : ℝ) = g (t.val : ℝ)) (z : ℝ) : f z = g z := by
  apply b.ext_elem; intro i
  obtain ⟨P,hP,ep⟩ := hf.coord (b.coord i); obtain ⟨Q,hQ,eq⟩ := hg.coord (b.coord i)
  have heq : P=Q := Polynomial.eq_of_natDegree_lt_card_of_eval_eq _ _ (f := fun t : Fin (n+1) => (t.val : ℝ)) (fun a b h => Fin.ext (by change (a.val : ℝ) = b.val at h; exact_mod_cast h)) (fun t => by rw [ep,eq,he t]) (by simp; omega)
  exact (ep z).symm.trans (heq ▸ eq z)
end F4InstantonComplex
