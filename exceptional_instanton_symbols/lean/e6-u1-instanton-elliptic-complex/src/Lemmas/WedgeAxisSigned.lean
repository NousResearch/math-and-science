import Lemmas.WedgeAxisCAR
namespace E6InstantonComplex.AxisCAR
noncomputable section
@[simp] lemma s1_at (a : I) : (s1 a).1 0 = a := rfl
@[simp] lemma s2_at0 (a b : I) (h : a < b) : (s2 a b h).1 0 = a := rfl
@[simp] lemma s2_at1 (a b : I) (h : a < b) : (s2 a b h).1 1 = b := rfl
@[simp] lemma s3_at0 (a b c : I) (h : a < b) (k : b < c) : (s3 a b c h k).1 0 = a := rfl
@[simp] lemma s3_at1 (a b c : I) (h : a < b) (k : b < c) : (s3 a b c h k).1 1 = b := rfl
@[simp] lemma s3_at2 (a b c : I) (h : a < b) (k : b < c) : (s3 a b c h k).1 2 = c := rfl
lemma ins1 (i a : I) : wedge1 (eVec i) (E (s1 a)) = (if h : i < a then E (s2 i a h) else if h : a < i then -E (s2 a i h) else 0) := by
  ext t
  have h01 := t.2 (show (0:Fin 2) < 1 by decide)
  rw [w2]
  split_ifs <;> simp only [e_apply,E_apply,tuple1_eq,tuple2_eq,s1_at,PiLp.neg_apply,PiLp.zero_apply] <;> grind
lemma ins2 (i a b : I) (hab : a < b) : wedge1 (eVec i) (E (s2 a b hab)) = (if h : i < a then E (s3 i a b h hab) else if h : a < i ∧ i < b then -E (s3 a i b h.1 h.2) else if h : b < i then E (s3 a b i hab h) else 0) := by
  ext t
  have h01 := t.2 (show (0:Fin 3) < 1 by decide)
  have h12 := t.2 (show (1:Fin 3) < 2 by decide)
  rw [w3]
  split_ifs <;> simp only [e_apply,E_apply,tuple2_eq,tuple3_eq,s2_at0,s2_at1,PiLp.neg_apply,PiLp.zero_apply] <;> grind
lemma del1 (i a : I) (v : Form 2) : (wedge1 (eVec i)).adjoint v (s1 a) = if h : i < a then v (s2 i a h) else if h : a < i then -v (s2 a i h) else 0 := by
  have h := (wedge1 (eVec i)).adjoint_inner_right (E (s1 a)) v
  rw [ins1] at h
  split_ifs at h ⊢ <;> simpa [E, EuclideanSpace.inner_single_left] using h
lemma del2 (i a b : I) (hab : a < b) (v : Form 3) : (wedge1 (eVec i)).adjoint v (s2 a b hab) = if h : i < a then v (s3 i a b h hab) else if h : a < i ∧ i < b then -v (s3 a i b h.1 h.2) else if h : b < i then v (s3 a b i hab h) else 0 := by
  have h := (wedge1 (eVec i)).adjoint_inner_right (E (s2 a b hab)) v
  rw [ins2] at h
  split_ifs at h ⊢ <;> simpa [E, EuclideanSpace.inner_single_left] using h
set_option maxHeartbeats 1000000 in
lemma carCoord (i j a b : I) (h : a < b) (v : Form 2) : (wedge1 (eVec i)).adjoint (wedge1 (eVec j) v) (s2 a b h) + wedge1 (eVec j) ((wedge1 (k := 1) (eVec i)).adjoint v) (s2 a b h) = (if i = j then v (s2 a b h) else 0) := by
  simp only [del2, w2, s2_at0,s2_at1,del1]
  split_ifs <;> simp only [w3,s3_at0,s3_at1,s3_at2,e_apply] <;> grind
end
end E6InstantonComplex.AxisCAR
namespace E6InstantonComplex
open AxisCAR
theorem wedgeAxisCAR (i j : Fin 54) : (wedge1 (k := 2) (eVec i)).adjoint.comp (wedge1 (eVec j)) + (wedge1 (k := 1) (eVec j)).comp (wedge1 (eVec i)).adjoint = (if i = j then (1 : Module.End ℝ (Form 2)) else 0) := by
  apply LinearMap.ext; intro v; ext t
  obtain ⟨a,b,h,rfl⟩ : ∃ a b h, t = s2 a b h := ⟨_,_,t.2 (show (0:Fin 2) < 1 by decide),tuple2_eq.mpr ⟨rfl,rfl⟩⟩
  by_cases hij : i = j <;> simpa [hij] using carCoord i j a b h v
end E6InstantonComplex
