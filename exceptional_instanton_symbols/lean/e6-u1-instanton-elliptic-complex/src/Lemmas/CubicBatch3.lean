import Lemmas.CubicBatch3a
import Lemmas.CubicBatch3b
namespace E6InstantonComplex.RCSparse
theorem cb3 : batchProp 3 := by
  intro g i
  by_cases h : g.val < 6
  · exact cb3a ⟨_,h⟩ i
  · have H := cb3b ⟨g.val-6,by omega⟩ i
    have E : 45+(g.val-6) = 13*3+g.val := by omega
    simpa only [Fin.val_mk,E] using H
end E6InstantonComplex.RCSparse
