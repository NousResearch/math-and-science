import Lemmas.SpinModel

namespace F4Spin9InstantonObstruction

private def stepMask (a : Fin 9) : Fin 16 := if h : a.val < 8 then ⟨8 + a.val, by omega⟩ else 0
private def step (a : Fin 9) (r : Fin 16) := r ^^^ stepMask a
private def ab (g : Fin 36) := pairs36.getD g.val (0,1)
private def mask (g : Fin 36) := step (ab g).2 (step (ab g).1 0)
private def sg (g : Fin 36) (r : Fin 16) : ℤ :=
  let k := step (ab g).1 r
  gamma9 (ab g).1 r k * gamma9 (ab g).2 k (step (ab g).2 k)

-- Four upper-triangular coordinates in each four-generator block.
-- Singleton blocks repeat the first coordinate to keep the scale uniform.
private def row (m : Fin 16) (p : Fin 4) : Fin 16 :=
  if m.val ≥ 8 then 0 else if m.val = 1 then ⟨2*p.val, by omega⟩
  else if m.val < 4 then ⟨4*(p.val/2) + p.val%2, by omega⟩ else ⟨p.val, by omega⟩

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

private theorem gammaOff : ∀ (a : Fin 9) (r k : Fin 16), k ≠ step a r → gamma9 a r k = 0 := by decide +kernel
private theorem stepMaskEq : ∀ (g : Fin 36) (r : Fin 16), step (ab g).2 (step (ab g).1 r) = r ^^^ mask g := by decide +kernel
private theorem xorCancel : ∀ (r m n : Fin 16), r ^^^ m = r ^^^ n → m = n := by decide +kernel
private theorem rowLt : ∀ (g : Fin 36) (p : Fin 4), row (mask g) p < row (mask g) p ^^^ mask g := by decide +kernel
private theorem signDot : ∀ (g h : Fin 36), mask g = mask h →
  ∑ p : Fin 4, sg g (row (mask g) p) * sg h (row (mask g) p) = (if g = h then (4 : ℤ) else 0) := by decide +kernel

private theorem entry (h : Fin 36) (r c : Fin 16) : spin9Entry h r c =
  if c = r ^^^ mask h then (sg h r : ℝ) else 0 := by
  change ((∑ k : Fin 16, gamma9 (ab h).1 r k * gamma9 (ab h).2 k c : ℤ) : ℝ) = _
  rw [Finset.sum_eq_single (step (ab h).1 r)]
  · split_ifs with hc
    · subst c
      simp only [sg, stepMaskEq]
    · have hnot : c ≠ step (ab h).2 (step (ab h).1 r) := by rwa [stepMaskEq]
      simp [gammaOff _ _ _ hnot]
  · intro j _ hj
    simp [gammaOff _ _ _ hj]
  · simp

private def tup (g : Fin 36) (p : Fin 4) : IncTuple 2 :=
  ⟨![row (mask g) p, row (mask g) p ^^^ mask g], by
    rw [Fin.strictMono_iff_lt_succ]; intro i; fin_cases i; exact rowLt g p⟩

private theorem coord (g h : Fin 36) (p : Fin 4) :
  (EuclideanSpace.proj (tup g p)) (spin9Form h) =
    if mask g = mask h then (sg h (row (mask g) p) : ℝ) else 0 := by
  change spin9Entry h (row (mask g) p) (row (mask g) p ^^^ mask g) = _
  rw [entry]
  by_cases hm : mask g = mask h
  · rw [ite_eq_left hm, ite_eq_left (congrArg (fun m => row (mask g) p ^^^ m) hm)]
  · rw [ite_eq_right hm, ite_eq_right (fun he => hm (xorCancel _ _ _ he))]

private noncomputable def probe (g : Fin 36) : Form 2 →ₗ[ℝ] ℝ :=
  ∑ p : Fin 4, (sg g (row (mask g) p) : ℝ) • (EuclideanSpace.proj (tup g p)).toLinearMap

private theorem probe_spin (g h : Fin 36) : probe g (spin9Form h) = if g = h then 4 else 0 := by
  simp only [probe, LinearMap.sum_apply, LinearMap.smul_apply, ContinuousLinearMap.coe_coe,
    smul_eq_mul, coord]
  by_cases hm : mask g = mask h
  · simp only [ite_eq_left hm]
    have hd := signDot g h hm
    by_cases e : g = h
    · rw [ite_eq_left e] at hd ⊢
      exact_mod_cast hd
    · rw [ite_eq_right e] at hd ⊢
      exact_mod_cast hd
  · have e : g ≠ h := fun he => hm (congrArg mask he)
    simp [hm,e]

theorem spinDim : Module.finrank ℝ spin9Subspace = 36 := by
  have hi : LinearIndependent ℝ spin9Form := by
    rw [Fintype.linearIndependent_iff]
    intro x hx g
    have hz := congrArg (probe g) hx
    simp only [map_sum, map_smul, map_zero, probe_spin, smul_eq_mul, mul_ite, mul_zero, Fintype.sum_ite_eq] at hz
    exact (mul_eq_zero.mp hz).resolve_right (by norm_num)
  exact finrank_span_eq_card hi

end F4Spin9InstantonObstruction
