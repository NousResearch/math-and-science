import Lemmas.HighestRowDefects
namespace E6InstantonComplex.HB.Four
abbrev X := Fin 16
abbrev x (i:X) : J := ⟨11+i.val,by omega⟩
abbrev y (i:X) : J := if i.val<8 then 2 else 1
abbrev sign (i:X) : ℤ := if i.val<8 then 1 else -1
def ref (i:X) (k:TFLabel) : ℤ := chartZM k (x i) (y i)
set_option maxHeartbeats 60000000 in
lemma piv : ∀ i j:X, ref i (.inr (x j)) = if i=j then 2 else 0 := by decide +kernel
set_option maxHeartbeats 60000000 in
theorem classify : ∀ i:X, ∀ b : Fin 10, (∀ k:TFLabel, chartZM k (x i) ⟨1+b.val,by omega⟩ = 0) ∨ ∃ n:X, (∀ k:TFLabel, chartZM k (x i) ⟨1+b.val,by omega⟩ = ref n k) ∨ (∀ k:TFLabel, chartZM k (x i) ⟨1+b.val,by omega⟩ = -ref n k) := by intro i; fin_cases i <;> decide +kernel
set_option maxHeartbeats 60000000 in
lemma off0 : ∀ y : Fin 10, ∀ k: TFLabel, chartZM k 0 ⟨1+y.val,by omega⟩=0 := by decide +kernel
end E6InstantonComplex.HB.Four
