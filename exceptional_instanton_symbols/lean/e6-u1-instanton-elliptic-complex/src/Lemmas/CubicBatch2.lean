import Lemmas.CubicBatch2a
import Lemmas.CubicBatch2b
namespace E6InstantonComplex.RCSparse
theorem cb2 : batchProp 2 := by
  intro g i
  by_cases h : g.val < 6
  · exact cb2a ⟨_,h⟩ i
  · have H := cb2b ⟨g.val-6,by omega⟩ i
    have E : 32+(g.val-6) = 13*2+g.val := by omega
    simpa only [Fin.val_mk,E] using H
end E6InstantonComplex.RCSparse
