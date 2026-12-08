import Lemmas.HighestLowReplay
namespace E6InstantonComplex.HB
/-- In each of the two low weights every deleted row is an integral signed sum of retained rows. -/
theorem low_rows_span (j:Fin 7) (hj : j.val < 2) (u : Head j) : zrow u.1.1 ∈ Rspace j true :=
  Low.sound j u.1.1 u.1.2.1 _ (Low.hit j hj u)
end E6InstantonComplex.HB
