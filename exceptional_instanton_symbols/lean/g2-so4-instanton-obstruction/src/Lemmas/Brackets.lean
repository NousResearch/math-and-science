import Lemmas.Data
namespace G2So4InstantonObstruction

-- Carry out the finite matrix calculations in the exact quadratic integer ring.
private abbrev Z3 := Zsqrtd 3
private noncomputable def brReal : Z3 →+* ℝ :=
  Zsqrtd.lift ⟨Real.sqrt 3, by norm_num [Real.mul_self_sqrt]⟩
private theorem brRoot : brReal Zsqrtd.sqrtd = Real.sqrt 3 := by
  simp [brReal, Zsqrtd.lift_apply_apply, Zsqrtd.sqrtd]
private def brUpper (g : Fin 6) (r c : Fin 8) : Z3 :=
  match g.val, r.val, c.val with
  | 0, 0, 5 => Zsqrtd.sqrtd
  | 0, 1, 4 => -Zsqrtd.sqrtd
  | 0, 2, 7 => Zsqrtd.sqrtd
  | 0, 3, 6 => -Zsqrtd.sqrtd
  | 0, 4, 7 => -2
  | 0, 5, 6 => -2
  | 1, 0, 4 => -Zsqrtd.sqrtd
  | 1, 1, 5 => -Zsqrtd.sqrtd
  | 1, 2, 6 => -Zsqrtd.sqrtd
  | 1, 3, 7 => -Zsqrtd.sqrtd
  | 1, 4, 6 => -2
  | 1, 5, 7 => 2
  | 2, 0, 1 => 3
  | 2, 2, 3 => 3
  | 2, 4, 5 => 1
  | 2, 6, 7 => 1
  | 3, 0, 3 => 1
  | 3, 1, 2 => -1
  | 3, 4, 7 => 1
  | 3, 5, 6 => -1
  | 4, 0, 2 => -1
  | 4, 1, 3 => -1
  | 4, 4, 6 => -1
  | 4, 5, 7 => -1
  | 5, 0, 1 => 1
  | 5, 2, 3 => -1
  | 5, 4, 5 => 1
  | 5, 6, 7 => -1
  | _, _, _ => 0
private theorem brReal_upper (g r c) : brReal (brUpper g r c) = so4Upper g r c := by
  unfold brUpper so4Upper
  generalize (g : ℕ) = a, (r : ℕ) = b, (c : ℕ) = d
  split <;> simp only [brRoot, map_neg, map_ofNat, map_one, map_zero]
private def brEntry (g : Fin 6) (r c : Fin 8) : Z3 :=
  if r.val < c.val then brUpper g r c else if c.val < r.val then -brUpper g c r else 0
private theorem brReal_entry (g r c) : brReal (brEntry g r c) = so4Entry g r c := by
  by_cases h : r.val < c.val <;> by_cases h' : c.val < r.val <;>
    simp only [brEntry, so4Entry, h, h', ite_true, ite_false, brReal_upper, map_zero, map_neg]
private def brComm (g h : Fin 6) (r c : Fin 8) : Z3 :=
  let f := fun k => brEntry g r k * brEntry h k c - brEntry h r k * brEntry g k c
  f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7
private theorem brReal_comm (g h r c) : brReal (brComm g h r c) = matComm g h r c := by
  simp only [matComm, Fin.sum_univ_eight, brComm, map_add, map_sub, map_mul, brReal_entry]
private theorem brTransport (g h j : Fin 6) (w : ∀ r c : Fin 8, brComm g h r c = 2 * brEntry j r c) (r c : Fin 8) :
    matComm g h r c = 2 * so4Entry j r c := by
  simpa only [brReal_comm, map_mul, map_ofNat, brReal_entry] using congrArg brReal (w r c)
private theorem brTransportZero (g h : Fin 6) (w : ∀ r c : Fin 8, brComm g h r c = 0) :
    ∀ r c : Fin 8, matComm g h r c = 0 := by
  intro r c
  simpa only [brReal_comm, map_zero] using congrArg brReal (w r c)

-- Keep each kernel decision to a single pair of generators.
private abbrev B (g h j : Fin 6) := ∀ r c : Fin 8, brComm g h r c = 2 * brEntry j r c
private abbrev C (g h : Fin 6) := ∀ r c : Fin 8, brComm g h r c = 0
set_option maxHeartbeats 1500000
private theorem b0 : B 0 1 2 := by decide +kernel
private theorem b1 : B 1 2 0 := by decide +kernel
private theorem b2 : B 2 0 1 := by decide +kernel
private theorem b3 : B 3 4 5 := by decide +kernel
private theorem b4 : B 4 5 3 := by decide +kernel
private theorem b5 : B 5 3 4 := by decide +kernel
private theorem c03 : C 0 3 := by decide +kernel
private theorem c04 : C 0 4 := by decide +kernel
private theorem c05 : C 0 5 := by decide +kernel
private theorem c13 : C 1 3 := by decide +kernel
private theorem c14 : C 1 4 := by decide +kernel
private theorem c15 : C 1 5 := by decide +kernel
private theorem c23 : C 2 3 := by decide +kernel
private theorem c24 : C 2 4 := by decide +kernel
private theorem c25 : C 2 5 := by decide +kernel

theorem brackets : (∀ r c : Fin 8,
    matComm 0 1 r c = 2 * so4Entry 2 r c ∧ matComm 1 2 r c = 2 * so4Entry 0 r c ∧
    matComm 2 0 r c = 2 * so4Entry 1 r c ∧ matComm 3 4 r c = 2 * so4Entry 5 r c ∧
    matComm 4 5 r c = 2 * so4Entry 3 r c ∧ matComm 5 3 r c = 2 * so4Entry 4 r c) ∧
    (∀ i j : Fin 3, ∀ r c : Fin 8, matComm ⟨i.val, by omega⟩ ⟨3+j.val, by omega⟩ r c = 0) := by
  constructor
  · intro r c
    exact ⟨brTransport _ _ _ b0 r c, brTransport _ _ _ b1 r c, brTransport _ _ _ b2 r c,
      brTransport _ _ _ b3 r c, brTransport _ _ _ b4 r c, brTransport _ _ _ b5 r c⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> apply brTransportZero
    all_goals first | exact c03 | exact c04 | exact c05 | exact c13 | exact c14 | exact c15 | exact c23 | exact c24 | exact c25
end G2So4InstantonObstruction
