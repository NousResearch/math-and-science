import Lemmas.SparseRankOps
namespace Spin10InstantonComplex.SparseRank
variable {I : Type*} [DecidableEq I]
/-- Use one unit of fuel per input column; a successful pivot subtracts its multiples
from all subsequent columns. There is no modular or numerical rank assumption. -/
def run : Nat → List (Col I) → Nat
  | 0, _ => 0
  | _+1, [] => 0
  | n+1, p::xs => match pivot? p with
    | none => run n xs
    | some i => run n (xs.map (clear i p)) + 1

def rank (xs : List (Col I)) := run xs.length xs

variable (K : Type*) [Field K] [CharZero K]
def span (xs : List (Col I)) : Submodule K (I → K) :=
  Submodule.span K {v | ∃ x ∈ xs, value K x = v}

theorem span_le_iff {xs : List (Col I)} {S : Submodule K (I → K)} :
    span K xs ≤ S ↔ ∀ x ∈ xs, value K x ∈ S := by
  refine ⟨fun h x hx => h (Submodule.subset_span ⟨x,hx,rfl⟩), fun h => ?_⟩
  apply Submodule.span_le.mpr
  rintro _ ⟨x,hx,rfl⟩
  exact h x hx

theorem mem_span {x : Col I} {xs : List (Col I)} (h : x ∈ xs) : value K x ∈ span K xs :=
  (span_le_iff K).mp le_rfl _ h

theorem span_nil : span K ([] : List (Col I)) = ⊥ :=
  le_antisymm ((span_le_iff K).mpr (fun _ hx => (List.not_mem_nil hx).elim)) bot_le

theorem span_cons (p : Col I) (xs : List (Col I)) :
    span K (p::xs) = span K xs ⊔ Submodule.span K {value K p} := by
  apply le_antisymm
  · apply (span_le_iff K).mpr
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
    · exact Submodule.mem_sup_left (mem_span K hx)
  · apply sup_le
    · exact (span_le_iff K).mpr fun x hx => mem_span K (by simp [hx])
    · exact (Submodule.span_singleton_le_iff_mem _ _).mpr (mem_span K (by simp))

theorem span_reduction (i : I) (p : Col I) (xs : List (Col I)) :
    span K (p :: xs) = span K (p :: xs.map (clear i p)) := by
  have aux (S : Submodule K (I → K)) (hp : value K p ∈ S) (x : Col I) :
      value K (clear i p x) ∈ S ↔ value K x ∈ S := by
    rw [value_clear]
    exact S.sub_mem_iff_left (S.smul_mem _ hp)
  apply le_antisymm <;> apply (span_le_iff K).mpr
  · intro x hx
    have hp := mem_span K (List.mem_cons_self (a := p) (l := xs.map (clear i p)))
    rcases List.mem_cons.mp hx with rfl|hx
    · exact hp
    · exact (aux _ hp x).mp (mem_span K (by simp [List.mem_map_of_mem hx]))
  · intro x hx
    have hp := mem_span K (List.mem_cons_self (a := p) (l := xs))
    rcases List.mem_cons.mp hx with rfl|hx
    · exact hp
    · rcases List.mem_map.mp hx with ⟨y,hy,rfl⟩
      exact (aux _ hp y).mpr (mem_span K (by simp [hy]))

theorem run_sound [Fintype I] (n : Nat) (xs : List (Col I)) (hn : xs.length ≤ n) :
    Module.finrank K (span K xs) = run n xs := by
  induction n generalizing xs with
  | zero =>
    obtain rfl : xs = [] := List.length_eq_zero_iff.mp (by omega)
    rw [span_nil]; simp [run]
  | succ n ih =>
    cases xs with
    | nil => rw [span_nil]; simp [run]
    | cons p xs =>
      have hn' : xs.length ≤ n := by simpa using hn
      cases e : pivot? p with
      | none =>
        have hz : value K p = 0 := by ext i; simp [value,pivot_none e]
        rw [span_cons,hz,Submodule.span_zero_singleton,sup_bot_eq,ih xs hn']; simp [run,e]
      | some i =>
        have hp := pivot_some e
        let ys := xs.map (clear i p)
        have hk : span K ys ≤ (LinearMap.proj (R := K) (φ := fun _ : I => K) i).ker := by
          apply (span_le_iff K).mpr
          intro x hx
          rcases List.mem_map.mp hx with ⟨y,_,rfl⟩
          change ((coord i (clear i p y) : ℚ) : K) = 0
          rw [coord_clear_self hp]; simp
        have hv : value K p ∉ span K ys := fun h =>
          (Rat.cast_ne_zero.mpr hp : (coord i p : K) ≠ 0) (hk h)
        rw [span_reduction K i p xs,span_cons,Submodule.finrank_sup_span_singleton hv,
          ih ys (by simpa [ys] using hn')]
        simp [run,e,ys]

theorem rank_sound [Fintype I] (xs : List (Col I)) :
    Module.finrank K (span K xs) = rank xs := run_sound K _ _ le_rfl

theorem rank_matrix {J : Type*} [Fintype I] [Fintype J] (A : Matrix I J ℤ)
    (cs : J → Col I) (js : List J) (cover : ∀ j, j ∈ js)
    (repr : ∀ j i, coord i (cs j) = (A i j : ℚ)) :
    (A.map (fun z : ℤ => (z : K))).rank = rank (js.map cs) := by
  have hv (j : J) : value K (cs j) = (A.map (fun z : ℤ => (z : K))).col j := by
    funext i; simp [value,repr]
  have he : Set.range (A.map (fun z : ℤ => (z : K))).col = {v | ∃ x ∈ js.map cs, value K x = v} := by
    ext v; constructor
    · rintro ⟨j,rfl⟩
      exact ⟨cs j,List.mem_map_of_mem (cover j),hv j⟩
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hx
      exact ⟨j,(hv j).symm⟩
  rw [Matrix.rank_eq_finrank_span_cols,he]
  exact rank_sound K _
end Spin10InstantonComplex.SparseRank
