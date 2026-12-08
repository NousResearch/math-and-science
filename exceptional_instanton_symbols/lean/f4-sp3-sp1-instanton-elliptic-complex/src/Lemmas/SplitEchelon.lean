import Mathlib
namespace F4Sp3Sp1InstantonComplex
abbrev ZRows.spanC {I A : Type*} (v : I → A → ℤ) := Submodule.span ℂ (Set.range (fun i a => (v i a : ℂ)))
theorem zPivotLI {n : ℕ} {A : Type*} (v : Fin n → A → ℤ) (p : Fin n → A) (diag : ∀ i, v i (p i) ≠ 0) (tri : ∀ i j, i < j → v j (p i) = 0) : LinearIndependent ℂ (fun i a => (v i a : ℂ)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have he := congrFun hc (p i)
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at he
    rw [Finset.sum_eq_single i] at he
    · exact (mul_eq_zero.mp he).resolve_right (by exact_mod_cast diag i)
    · intro j hj hji
      rcases lt_or_gt_of_ne hji with h|h
      · simp [ih j h]
      · simp [tri i j h]
    · simp
private theorem zDecomp_mem {I A : Type*} (v : I → A → ℤ) (l : List (I × ℤ)) : (fun a => (((l.map (fun p => p.2*v p.1 a)).sum : ℤ) : ℂ)) ∈ ZRows.spanC v := by
  induction l with
  | nil => simp only [List.map_nil,List.sum_nil,Int.cast_zero]; exact (ZRows.spanC v).zero_mem
  | cons p l ih =>
    rcases p with ⟨i,b⟩
    have h := (ZRows.spanC v).add_mem ((ZRows.spanC v).smul_mem (b:ℂ) (Submodule.subset_span ⟨i,rfl⟩)) ih
    simpa [List.map_cons,List.sum_cons,Int.cast_add,Int.cast_mul,Pi.add_def,Pi.smul_def,smul_eq_mul] using h
def ZRows.Combinations {I J A : Type*} (v : I → A → ℤ) (w : J → A → ℤ) := ∀ i, ∃ (d : ℤ) (l : List (J × ℤ)), d ≠ 0 ∧ ∀ a, d * v i a = (l.map (fun p => p.2 * w p.1 a)).sum
theorem ZRows.combinations_le {I J A : Type*} {v : I → A → ℤ} {w : J → A → ℤ} (h : ZRows.Combinations v w) : ZRows.spanC v ≤ ZRows.spanC w := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  obtain ⟨d,l,hd,hl⟩ := h i
  apply ((ZRows.spanC w).smul_mem_iff (show (d : ℂ) ≠ 0 by exact_mod_cast hd)).mp
  convert zDecomp_mem w l using 1
  ext a
  change (d : ℂ) * (v i a : ℂ) = (((l.map (fun p => p.2 * w p.1 a)).sum : ℤ) : ℂ)
  exact (Int.cast_mul (α:=ℂ) d (v i a)).symm.trans (congrArg (fun z : ℤ => (z : ℂ)) (hl a))
def ZRows.Certificate {I A : Type*} (v : I → A → ℤ) (r : ℕ) := ∃ (w : Fin r → A → ℤ) (p : Fin r → A), (∀ i, w i (p i) ≠ 0) ∧ (∀ i j, i < j → w j (p i) = 0) ∧ ZRows.Combinations v w ∧ ZRows.Combinations w v
theorem sparse_echelon_sound {I A : Type*} {v : I → A → ℤ} {r : ℕ} (h : ZRows.Certificate v r) : Module.finrank ℂ (ZRows.spanC v) = r := by
  obtain ⟨w,p,hd,ht,hw,hv⟩ := h
  rw [le_antisymm (ZRows.combinations_le hw) (ZRows.combinations_le hv)]
  simpa only [Fintype.card_fin,ZRows.spanC] using finrank_span_eq_card (zPivotLI w p hd ht)
end F4Sp3Sp1InstantonComplex
