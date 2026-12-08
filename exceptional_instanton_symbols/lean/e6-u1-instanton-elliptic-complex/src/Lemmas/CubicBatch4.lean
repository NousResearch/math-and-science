import Lemmas.CubicBatch4a
import Lemmas.CubicBatch4b
namespace E6InstantonComplex.RCSparse
theorem cb4 : batchProp 4 := by
  intro g i
  by_cases h : g.val < 6
  · exact cb4a ⟨_,h⟩ i
  · have H := cb4b ⟨g.val-6,by omega⟩ i
    have E : 58+(g.val-6) = 13*4+g.val := by omega
    simpa only [Fin.val_mk,E] using H
end E6InstantonComplex.RCSparse
