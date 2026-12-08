import Lemmas.PencilAtlasWords
import Lemmas.PencilRealRankCap
import Lemmas.AlbertGradedBase
import Lemmas.AlbertElementaryActions
import Lemmas.AlbertRanks
import Lemmas.TraceGram
namespace E6InstantonComplex
/-- Build all real-input pencils by transporting a single complex graded complement. -/
theorem albertPencilData (k : Fin 27) : Nonempty (PencilData k) := by
  obtain ⟨a,c,hc,h⟩ := pencilAtlasFromGenerators albertElementaryActions k
  exact pencilOfGradedAction k albertGradedBase.some a c hc h (pencilRealRankCap albertRanks.2 gramGapOne)
end E6InstantonComplex
