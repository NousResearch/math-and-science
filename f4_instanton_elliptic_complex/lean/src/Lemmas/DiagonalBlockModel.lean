import Lemmas.OrbitModel
import Lemmas.F4Projector
import Lemmas.Interpolation
namespace F4InstantonComplex
noncomputable section
def pencil (s t : ℝ) : Form 2 →ₗ[ℝ] Form 2 := let E := wedge1 (k:=2) (diagV s t); (3 : ℝ) • (LinearMap.adjoint E).comp (((192 : ℝ) • LinearMap.id - (32 : ℝ) • frame3 + frame3.comp frame3).comp E)
def blockTest (s t : ℝ) (h : Fin 32) : Prop := by
  classical
  let C := blockMat h (pencil s t)
  let q := s^2+3*t^2
  let l := if h.val<16 then s+t else if h.val<24 then -s+t else -2*t
  let a := if h.val<8 then 216*q else 432*q-162*l^2
  let b := if h.val<8 then 504*q else 336*q+126*l^2
  let Y := C * ((a+b) • (1 : Matrix (blockIx 2 h) (blockIx 2 h) ℝ) - C)
  exact if h.val=0 then C=0 else C*Y=(a*b) • C ∧ Y.trace=8*a*b
namespace DiagCert
open Polynomial
def H (n : ℕ) (f : ℝ → ℝ → ℝ) : Prop := (∀ r s t, f (r*s) (r*t) = r^n*f s t) ∧ ∀ a b c d : ℝ, ∃ p : Polynomial ℝ, p.natDegree ≤ n ∧ ∀ x, f (a+b*x) (c+d*x) = p.eval x
lemma H.const (c : ℝ) : H 0 (fun _ _ => c) := ⟨by simp,fun _ _ _ _ => ⟨C c,by simp,by simp⟩⟩
private lemma line (a b : ℝ) : ∃ p : Polynomial ℝ, p.natDegree ≤ 1 ∧ ∀ x, a+b*x = p.eval x := ⟨C a + C b * X, Polynomial.natDegree_add_le_of_degree_le (by simp) (by compute_degree), by simp⟩
lemma H.s : H 1 (fun s _ => s) := ⟨by simp, fun a b _ _ => line a b⟩
lemma H.t : H 1 (fun _ t => t) := ⟨by simp, fun _ _ c d => line c d⟩
lemma H.add {n f g} (hf : H n f) (hg : H n g) : H n (fun s t => f s t+g s t) := by
  refine ⟨fun r s t => by dsimp only; rw [hf.1,hg.1,mul_add],?_⟩
  intro a b c d; obtain ⟨p,hp,ep⟩ := hf.2 a b c d; obtain ⟨q,hq,eq⟩ := hg.2 a b c d
  exact ⟨p+q, (natDegree_add_le ..).trans (max_le hp hq),by simp [ep,eq]⟩
lemma H.neg {n f} (hf : H n f) : H n (fun s t => -f s t) := by
  refine ⟨fun r s t => by dsimp only; rw [hf.1,mul_neg],?_⟩
  intro a b c d; obtain ⟨p,hp,ep⟩ := hf.2 a b c d; exact ⟨-p,by simpa using hp,by simp [ep]⟩
lemma H.sub {n f g} (hf : H n f) (hg : H n g) : H n (fun s t => f s t-g s t) := by simpa [sub_eq_add_neg] using hf.add hg.neg
lemma H.mul {n m f g} (hf : H n f) (hg : H m g) : H (n+m) (fun s t => f s t*g s t) := by
  refine ⟨fun r s t => by dsimp only; rw [hf.1,hg.1,pow_add]; ring,?_⟩
  intro a b c d; obtain ⟨p,hp,ep⟩ := hf.2 a b c d; obtain ⟨q,hq,eq⟩ := hg.2 a b c d
  exact ⟨p*q,(natDegree_mul_le ..).trans (Nat.add_le_add hp hq),by simp [ep,eq]⟩
lemma H.scale {n f} (hf : H n f) (c : ℝ) : H n (fun s t => c*f s t) := by simpa using (H.const c).mul hf
lemma H.sum {n} {ι : Type*} (I : Finset ι) {f : ι → ℝ → ℝ → ℝ} (hf : ∀ i, H n (f i)) : H n (fun s t => ∑ i ∈ I, f i s t) := by
  classical
  induction I using Finset.induction_on with
  | empty => exact ⟨by simp,fun _ _ _ _ => ⟨0,by simp, by simp⟩⟩
  | insert i I hi ih => simpa [Finset.sum_insert,hi] using (hf i).add ih
lemma H.vanish {n f} (hf : H n f) (hn : n ≤ 6) (hz : ∀ i : Fin 7, f 1 i.val = 0) : ∀ s t, f s t = 0 := by
  obtain ⟨p,hp,ep⟩ := hf.2 1 0 0 1
  have ep' (x : ℝ) : f 1 x = p.eval x := by simpa using ep x
  have zp := seven_point_identity p (hp.trans hn) (fun i => (ep' _).symm.trans (hz i))
  have ez (s t : ℝ) (hs : s ≠ 0) : f s t = 0 := by
    have e := hf.1 s 1 (t/s)
    rw [mul_one,show s*(t/s)=t by field_simp,ep',zp] at e
    simpa using e
  intro s t; obtain ⟨q,hq,eq⟩ := hf.2 1 1 t 0
  have eq' (x : ℝ) : f (1+x) t = q.eval x := by simpa using eq x
  have zq := seven_point_identity q (hq.trans hn) (fun i => (eq' _).symm.trans (ez _ _ (by positivity)))
  simpa [zq] using eq' (s-1)
end DiagCert
theorem diag_wedge_linear (s t : ℝ) : wedge1 (k:=2) (diagV s t) = s • wedge1 (eVec 0) + (Real.sqrt 3*t) • wedge1 (eVec 1) := by
  ext w p
  let del (a : Fin 3) : IncTuple 2 := ⟨p.val ∘ a.succAbove,p.property.comp (Fin.strictMono_succAbove a)⟩
  change (∑ a : Fin 3, (-1:ℝ)^a.val * (s * eVec 0 (p.val a) + (Real.sqrt 3*t)* eVec 1 (p.val a)) * w (del a)) = s * (∑ a : Fin 3, (-1:ℝ)^a.val * eVec 0 (p.val a) * w (del a)) + (Real.sqrt 3*t) * (∑ a : Fin 3, (-1:ℝ)^a.val * eVec 1 (p.val a) * w (del a))
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro a _; ring
end
end F4InstantonComplex
