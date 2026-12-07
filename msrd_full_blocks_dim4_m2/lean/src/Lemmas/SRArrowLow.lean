import Lemmas.SRAxisIntegral
open scoped Classical
noncomputable section
variable (F K : Type) [Field F] [Fintype F] [Field K] [Fintype K] [Algebra F K]
local notation "N" => Algebra.norm F (S:=K)
local notation "T" => Algebra.trace F K
local notation "σ" => FiniteField.frobeniusAlgHom F K
local notation "q" => (Fintype.card F : ℤ)

def srArrow (k u j : F) (c d x y t : K) := k*N x-T (σ x*(c*t))+(u*N y-T (σ y*(d*t))+j*N t)

def srArrowMass (k u j : F) (c d : K) : ℤ := ∑ t : K, ∑ y : K, ∑ x : K, srDelta F (srArrow F K k u j c d x y t)

theorem srArrowEval (hd : Module.finrank F K=2) (k u j : F) (c d : K) :
  srArrowMass F K k u j c d = srGaussFactor F K k 0 * srGaussFactor F K u 0 * (q-1) * (if (k=0 ∧ c≠0) ∨ (u=0 ∧ d≠0) then 1 else srGaussFactor F K (j-N c/k-N d/u) 0) := by
  let g := srGaussFactor F K
  have step (t : K) : (∑ y : K, ∑ x : K, srDelta F (srArrow F K k u j c d x y t)) = g k (c*t)*g u (d*t)*srDelta F ((j-N c/k-N d/u)*N t) := by
    simp only [srArrow,srAxisIntegral F K hd,←Finset.mul_sum]
    have he (y : K) : u*N y-T (σ y*(d*t))+j*N t - N c/k*N t=u*N y-T (σ y*(d*t))+(j-N c/k)*N t := by ring
    simp_rw [he,srAxisIntegral F K hd]; simp only [g,sub_mul]; ring
  unfold srArrowMass
  simp_rw [step]
  by_cases h : (k=0 ∧ c≠0) ∨ (u=0 ∧ d≠0)
  · simp only [h,ite_true,mul_one]; rw [Finset.sum_eq_single (0:K)]
    · simp [g,srDelta]
    · intro b _ hb; rcases h with ⟨r,s⟩|⟨r,s⟩ <;> simp [g,srGaussFactor,r,s,hb]
    · simp
  · have const (v : F) (z : K) (hn : ¬(v=0 ∧ z≠0)) (t : K) : g v (z*t)=g v 0 := by by_cases hv : v=0 <;> simp_all [g,srGaussFactor]
    simp only [h,ite_false,const k c (fun h' => h (Or.inl h')),const u d (fun h' => h (Or.inr h')),←Finset.mul_sum]
    have he (w : F) : (∑ t : K, srDelta F (w*N t))=g w 0*(q-1) := by simpa [g,srGaussFactor,srDelta] using srNormIntegral F K hd w 0
    rw [he]; ring

theorem srArrowLow (hd : Module.finrank F K=2) (k u j : F) (c d : K) (h : srArrowMass F K k u j c d < -(q^3)*(q-1)) : (k=0 ∧ c=0 ∧ u*j=N d) ∨ (u=0 ∧ d=0 ∧ k*j=N c) := by
  rw [srArrowEval F K hd] at h
  have hq : 1 < q := by exact_mod_cast Fintype.one_lt_card (α:=F)
  have pos : 0 < q-1 := by omega
  have pos3 := mul_pos (show 0<q^3 by positivity) pos
  by_contra! hbad
  by_cases hk : k=0 <;> by_cases hu : u=0 <;> by_cases hc : c=0 <;> by_cases hd' : d=0 <;> simp [srGaussFactor,hk,hu,hc,hd'] at h hbad <;> (try split_ifs at h) <;> first | contradiction | (exfalso; nlinarith only [h,pos3,mul_pos (show 0<q^4 by positivity) pos]) | (rename_i he; field_simp [hk,hu] at he; grind)
