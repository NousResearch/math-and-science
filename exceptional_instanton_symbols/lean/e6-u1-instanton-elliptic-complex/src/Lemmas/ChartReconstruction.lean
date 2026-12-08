import Lemmas.ChartIntegralAction
namespace E6InstantonComplex
open DSp
def chartPullZ (j : Fin 27) (k : TFLabel) : ChartZMatrix := (chartZPoly (chartZS j)).transpose * chartZM k * chartZPoly (-chartZS j)
def chartReconCoeff (m : ChartZMatrix) : TFLabel → ℤ
| .inl n => let (a,b) := derivPick n; (m a b - m b a) / (if n.val < 24 then -4 else -16)
| .inr n => if h : n.val < 3 then m n n / 2 else let (a,b) := derivPick (⟨n.val-3,by omega⟩ : Fin 52); (m a b + m b a) / 4
def ChartIntCheck (j : Fin 27) (k : TFLabel) : Prop := let m := chartPullZ j k; ∀ a b, m a b = ∑ n : TFLabel, chartReconCoeff m n * chartZM n a b
lemma chartIntCheck_mem (j : Fin 27) (k : TFLabel) (h : ChartIntCheck j k) : chartPullZ j k ∈ Submodule.span ℤ (Set.range chartZM) := by
  let P := Submodule.span ℤ (Set.range chartZM)
  have he : chartPullZ j k = ∑ n, chartReconCoeff (chartPullZ j k) n • chartZM n := by ext a b; rw [Matrix.sum_apply]; exact h a b
  rw [he]; exact P.sum_mem fun n _ => P.smul_mem _ (Submodule.subset_span ⟨n,rfl⟩)
theorem chartElementary_of_reconstruction (j : Fin 27) (hj : 11 ≤ j.val) (h : ∀ k, ChartIntCheck j k) : HasElementaryPencilAction j := chartElementary_of_integer j hj fun k => chartIntCheck_mem j k (h k)
end E6InstantonComplex
