import Lemmas.OrbitModel
namespace F4InstantonComplex
noncomputable section
/-- The traceless coordinate vector of diag(1,0,-1). -/
def regularH : V := diagV (1/2) (1/2)
/-- Orthogonal projection of the fixed diagonal on the active diagonal-difference line. -/
def regularPlane (i : Fin 26) : V := if i.val < 10 then diagV (-1/4) (1/4) else if i.val < 18 then diagV (1/2) (1/2) else diagV (1/2) 0
def regularGap (i : Fin 26) : ℝ := if 10 ≤ i.val ∧ i.val < 18 then 2 else -1
def regularCurve (i : Fin 26) (z : ℝ) : V := regularH + (-8*z^2/(1+z^2)^2) • regularPlane i + (2*z*(1-z^2)/(1+z^2)^2) • (regularGap i • eVec i)
theorem regular_rotation_velocity {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (h A B : E) : HasDerivAt (fun z : ℝ => h + (-8*z^2/(1+z^2)^2) • A + (2*z*(1-z^2)/(1+z^2)^2) • B) (2 • B) 0 := by
  have hi := hasDerivAt_id (0 : ℝ)
  have hs := hi.pow 2
  have hd := ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).add hs).pow 2
  have hA := ((hs.const_mul (-8)).div hd (by norm_num)).smul_const A
  have hB := (((hi.const_mul 2).mul ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub hs)).div hd (by norm_num)).smul_const B
  convert ((hasDerivAt_const (0 : ℝ) h).add hA).add hB using 1 <;> norm_num [id_def, Pi.add_def, two_smul]
@[simp] theorem regularCurve_zero (i : Fin 26) : regularCurve i 0 = regularH := by simp [regularCurve]
theorem regularCurve_deriv (i : Fin 26) : HasDerivAt (regularCurve i) (2 • (regularGap i • eVec i)) 0 := regular_rotation_velocity _ _ _
theorem normal_regular_slots (y : V) (hn : ∀ i : Fin 26, 2 ≤ i.val → inner ℝ (2 • (regularGap i • eVec i)) y = 0) : y = diagV (y 0) (y 1 / Real.sqrt 3) := by
  have hs : Real.sqrt 3 ≠ 0 := by positivity
  ext i
  change y i = (diagV _ _) i
  by_cases h0 : i = 0
  · subst i; simp [diagV, eVec]
  by_cases h1 : i = 1
  · subst i; simp [diagV, eVec]; field_simp
  have hi : 2 ≤ i.val := by
    by_contra! h
    have hor : i = 0 ∨ i = 1 := by omega
    exact hor.elim h0 h1
  have hz := hn i hi
  change inner ℝ (2 • (regularGap i • EuclideanSpace.single i 1)) y = 0 at hz
  simp [two_smul, inner_add_left, real_inner_smul_left, EuclideanSpace.inner_single_left] at hz
  have hg : regularGap i ≠ 0 := by unfold regularGap; split <;> norm_num
  simp [diagV, eVec, h0, h1]
  rcases hz with hh | hh <;> aesop
end
end F4InstantonComplex
