import Lemmas.Frozen
namespace E6InstantonComplex
private def singletonTuple (j : Fin 54) : IncTuple 1 := ⟨fun _ => j, fun a b h => by omega⟩
private def pairTuple (i j : Fin 54) (h : i < j) : IncTuple 2 := ⟨![i,j], Fin.strictMono_iff_lt_succ.mpr (fun k => by fin_cases k; exact h)⟩
private def oneEquiv : Fin 54 ≃ IncTuple 1 where
  toFun := singletonTuple
  invFun t := t.1 0
  left_inv _ := rfl
  right_inv t := by apply Subtype.ext; funext i; fin_cases i; rfl
private def pairEquiv : {p : Fin 54 × Fin 54 // p.1 < p.2} ≃ IncTuple 2 where
  toFun p := pairTuple p.val.1 p.val.2 p.property
  invFun t := ⟨(t.1 0, t.1 1), t.2 (by decide : (0 : Fin 2) < 1)⟩
  left_inv _ := rfl
  right_inv _ := by apply Subtype.ext; funext i; fin_cases i <;> rfl
private theorem weightedPairs (f : IncTuple 2 → ℝ) : (∑ i : Fin 54, ∑ j : Fin 54, if h : i < j then f (pairTuple i j h) else 0) = ∑ t, f t := by
  classical
  let g (p : Fin 54 × Fin 54) := if h : p.1 < p.2 then f (pairTuple p.1 p.2 h) else 0
  let s := Finset.univ.filter (fun p : Fin 54 × Fin 54 => p.1 < p.2)
  calc
    _ = ∑ p, g p := (Fintype.sum_prod_type g).symm
    _ = ∑ p ∈ s, g p := by apply (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm; intro x hx hn; simp at hn; simp [g, hn]
    _ = ∑ p : {p : Fin 54 × Fin 54 // p.1 < p.2}, g p.1 := Finset.sum_subtype s (by simp [s]) g
    _ = ∑ p : {p : Fin 54 × Fin 54 // p.1 < p.2}, f (pairEquiv p) := by
      apply Finset.sum_congr rfl; intro p _; change (if h : p.val.1 < p.val.2 then _ else _) = _; rw [dite_eq_left p.property]; rfl
    _ = ∑ t, f t := pairEquiv.sum_comp f
private theorem wedge_coord (X : V) (v : Form 1) (t : IncTuple 2) : wedge1 X v t = X (t.val 0) * v (singletonTuple (t.val 1)) - X (t.val 1) * v (singletonTuple (t.val 0)) := by
  have h0 : (⟨t.1 ∘ Fin.succ, t.2.comp (Fin.strictMono_succ)⟩ : IncTuple 1) = singletonTuple (t.val 1) := by ext k; fin_cases k; rfl
  have h1 : (⟨t.1 ∘ (1 : Fin 2).succAbove, t.2.comp (Fin.strictMono_succAbove 1)⟩ : IncTuple 1) = singletonTuple (t.val 0) := by ext k; fin_cases k; rfl
  simp [wedge1, Fin.sum_univ_two, h0, h1, sub_eq_add_neg]
theorem transverseWedgeNorm (x : V) (y : Form 1) (hy : y ∈ (d0 x).rangeᗮ) : ‖wedge1 x y‖^2 = ‖x‖^2 * ‖y‖^2 := by
  classical
  let Y (j : Fin 54) := y (singletonTuple j)
  let D (i j : Fin 54) := (x i * Y j - x j * Y i)^2
  let f (i j : Fin 54) := if i < j then D i j else 0
  have hw : ‖wedge1 x y‖^2 = ∑ i, ∑ j, f i j := by
    rw [EuclideanSpace.real_norm_sq_eq, ← weightedPairs]
    apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _
    dsimp [f]; split_ifs with h
    · rw [wedge_coord]; rfl
    · rfl
  have hd (i j) : D i j = f i j + f j i := by
    rcases lt_trichotomy i j with h|h|h
    · simp [f,h,not_lt_of_ge h.le]
    · subst j; simp [f,D]
    · simp [f,h,not_lt_of_ge h.le,D]; ring
  have he : (∑ i, ∑ j, D i j) = 2 * ‖wedge1 x y‖^2 := by
    simp_rw [hd, Finset.sum_add_distrib]; rw [Finset.sum_comm (f := fun i j => f j i), hw]; ring
  have hsym : (∑ i : Fin 54, ∑ j : Fin 54, x j ^2 * Y i ^2) = (∑ i : Fin 54, ∑ j : Fin 54, x i ^2 * Y j ^2) := Finset.sum_comm
  have hprod : (∑ i : Fin 54, ∑ j : Fin 54, x i^2 * Y j^2) = ‖x‖^2 * ‖y‖^2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, ← oneEquiv.sum_comp (fun t => y t^2), Finset.sum_mul]; simp_rw [Finset.mul_sum]; rfl
  have hcross : (∑ i : Fin 54, ∑ j : Fin 54, 2 * ((x i * Y i) * (x j * Y j))) = 2 * (∑ i : Fin 54, x i * Y i)^2 := by
    rw [pow_two, Finset.sum_mul]; simp_rw [Finset.mul_sum]
  have hd' i j : D i j = x i^2 * Y j^2 + x j^2 * Y i^2 - 2 * ((x i * Y i) * (x j * Y j)) := by dsimp [D]; ring
  simp_rw [hd',Finset.sum_sub_distrib,Finset.sum_add_distrib] at he
  rw [hsym,hprod,hcross] at he
  let u : Form 0 := (EuclideanSpace.equiv (IncTuple 0) ℝ).symm fun _ => 1
  have hz := (Submodule.mem_orthogonal _ _).mp hy (d0 x u) ⟨_,rfl⟩
  rw [PiLp.inner_apply, ← oneEquiv.sum_comp] at hz
  have hu (i : Fin 54) : d0 x u (oneEquiv i) = x i := by
    change (∑ j : Fin 1, (-1:ℝ)^(j:ℕ) * x i * 1) = x i
    simp
  simp only [Real.inner_apply,hu] at hz
  have hz' : (∑ i, x i * Y i) = 0 := hz
  rw [hz'] at he
  linarith
end E6InstantonComplex
