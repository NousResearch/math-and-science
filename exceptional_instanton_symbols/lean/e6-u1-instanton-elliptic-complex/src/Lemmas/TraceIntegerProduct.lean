import Lemmas.TraceBatch0
import Lemmas.TraceBatch1
import Lemmas.TraceBatch2
import Lemmas.TraceBatch3
import Lemmas.TraceBatch4
import Lemmas.TraceBatch5
import Lemmas.TraceBatch6
import Lemmas.TraceBatch7
namespace E6InstantonComplex
open TraceGr
attribute [local irreducible] xGrid packTest
set_option maxRecDepth 8000
set_option Elab.async false
theorem tfIntegerProduct : TFIntegerCubic := by
  apply ofBlocks; intro g; apply fast_sound
  let P (k : G) := packTest (xGrid k) = true
  have gather (k i : Fin 8) : P (Fin.ofNat 64 (8*k.val+i.val)) := by
    fin_cases k <;> first | exact batch0 i | exact batch1 i | exact batch2 i | exact batch3 i | exact batch4 i | exact batch5 i | exact batch6 i | exact batch7 i
  let i : Fin 8 := ⟨g.val%8,Nat.mod_lt _ (by decide)⟩
  let b : Fin 8 := ⟨g.val/8,by have := g.isLt; omega⟩
  have he : g = Fin.ofNat 64 (8*b.val+i.val) := by apply Fin.ext; change g.val = (8*(g.val/8)+g.val%8)%64; have := g.isLt; omega
  exact he.symm ▸ gather b i
end E6InstantonComplex
