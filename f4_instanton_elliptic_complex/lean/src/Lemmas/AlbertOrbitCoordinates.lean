import Lemmas.OrbitModel
namespace F4InstantonComplex
noncomputable section
abbrev AC := ℝ × V
def DX (q : AC) : Albert := { toAlbert q.2 with a := q.1 + (toAlbert q.2).a, b := q.1 + (toAlbert q.2).b, c := q.1 + (toAlbert q.2).c }
def EX (X : Albert) : AC := (jtrace X / 3, WithLp.toLp 2 fun i : Fin 26 => if i = 0 then (X.a-X.b)/2 else if i = 1 then Real.sqrt 3 * (X.a+X.b-2*X.c)/6 else if i.val < 10 then X.x ⟨(i.val-2)%8, Nat.mod_lt _ (by decide)⟩ else if i.val < 18 then X.y ⟨(i.val-10)%8, Nat.mod_lt _ (by decide)⟩ else X.z ⟨(i.val-18)%8, Nat.mod_lt _ (by decide)⟩)
@[simp] theorem EX_DX (q : AC) : EX (DX q) = q := by
  have hs : Real.sqrt 3 ≠ 0 := by positivity
  apply Prod.ext
  · simp [EX, DX, toAlbert, jtrace]; ring
  · ext i
    fin_cases i <;> first | rfl | (dsimp [EX, DX, toAlbert]; norm_num <;> field_simp <;> ring)
@[simp] theorem DX_EX (X : Albert) : DX (EX X) = X := by
  have hs : Real.sqrt 3 ≠ 0 := by positivity
  cases X with
  | mk a b c x y z =>
    dsimp only [DX]; rw [Albert.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals first | (funext i; fin_cases i <;> rfl) | (simp [EX, toAlbert, jtrace]; field_simp; ring)
@[simp] theorem DX_zero (v : V) : DX (0,v) = toAlbert v := by simp [DX]
def traceCoordinates : Albert ≃ AC := ⟨EX, DX, DX_EX, EX_DX⟩
theorem exists_trace_coordinates : ∃ c : Albert ≃ ℝ × V, ∀ v, c (toAlbert v) = (0,v) := by
  refine ⟨traceCoordinates, fun v => ?_⟩
  change EX (toAlbert v) = _
  rw [← DX_zero, EX_DX]
end
end F4InstantonComplex
