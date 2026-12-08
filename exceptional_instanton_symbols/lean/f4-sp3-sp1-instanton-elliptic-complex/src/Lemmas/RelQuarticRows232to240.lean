import Lemmas.RelQuarticRowsK
import Lemmas.RelQuarticRowsL
import Lemmas.RelQuarticRowsM232
import Lemmas.RelQuarticRowsM234
import Lemmas.RelQuarticRowsM236
import Lemmas.RelQuarticRowsM238
namespace F4Sp3Sp1InstantonComplex.RelQ
theorem rowsM : Interval 232 240 := joinPart (joinPart rowsM232 rowsM234) (joinPart rowsM236 rowsM238)
theorem rows216to240 : Interval 216 240 := joinPart rowsK (joinPart rowsL rowsM)
end F4Sp3Sp1InstantonComplex.RelQ
