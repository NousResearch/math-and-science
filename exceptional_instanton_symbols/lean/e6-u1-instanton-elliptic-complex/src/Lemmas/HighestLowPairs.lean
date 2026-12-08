import Lemmas.HighestRowDefects
import Lemmas.CubicSparseReflection
namespace E6InstantonComplex.HB.Low
abbrev ZList := RCSparse.Row TFLabel
def keys : List TFLabel := (List.finRange 52).map Sum.inl ++ (List.finRange 27).map Sum.inr
def cached (a b : J) : ZList := RCSparse.tab keys (fun k => chartZM k a b)
theorem value (a b : J) (k : TFLabel) : RCSparse.coeff (cached a b) k = chartZM k a b := by
 have hm : k ∈ keys := by cases k <;> simp [keys]
 rw [cached,RCSparse.coeff_tab _ _ _ (by decide +kernel : keys.Nodup),ite_eq_left hm]
end E6InstantonComplex.HB.Low
