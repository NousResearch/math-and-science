import Lemmas.AxisRot
import Lemmas.AxisTrans
namespace E7Su8InstantonComplex
theorem AxisAction (q : Bool) (g : Fin 63) (i j : Fin 70) : AxisSign q i * AxisSign q j * splitEntry g (AxisMove q i) (AxisMove q j) = AxisA q g * splitEntry (AxisGen q g) i j + AxisB q g * splitEntry 6 i j := by
  apply AxisTestSound; cases q; exacts [AxisRot g j,AxisTrans g j]
end E7Su8InstantonComplex
