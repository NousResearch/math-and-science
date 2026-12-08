import Lemmas.QuartZeroFullAssembly
import Lemmas.QuartZeroFullN00
import Lemmas.QuartZeroFullN01
import Lemmas.QuartZeroFullN02
import Lemmas.QuartZeroFullN03
import Lemmas.QuartZeroFullN04
import Lemmas.QuartZeroFullN05
import Lemmas.QuartZeroFullN06
import Lemmas.QuartZeroFullN07
import Lemmas.QuartZeroFullN08
import Lemmas.QuartZeroFullN09
import Lemmas.QuartZeroFullN10
import Lemmas.QuartZeroFullN11
import Lemmas.QuartZeroFullN12
namespace E8E7Sp1InstantonComplex.Replay.QuartNum.ZeroFull
open Sparse Pack
attribute [local irreducible] Pack.checkN
theorem fullRank : Module.finrank ℂ (space (quartBlock false 13619756937612)) = 1820 := by
  apply rankOfNull
  intro i
  have hi := i.isLt
  by_cases h : i.val<16
  · exact n0 ⟨i.val,h⟩
  by_cases h1 : i.val<32
  · convert n1 ⟨i.val-16,by omega⟩ using 2; dsimp; omega
  by_cases h2 : i.val<48
  · convert n2 ⟨i.val-32,by omega⟩ using 2; dsimp; omega
  by_cases h3 : i.val<64
  · convert n3 ⟨i.val-48,by omega⟩ using 2; dsimp; omega
  by_cases h4 : i.val<80
  · convert n4 ⟨i.val-64,by omega⟩ using 2; dsimp; omega
  by_cases h5 : i.val<96
  · convert n5 ⟨i.val-80,by omega⟩ using 2; dsimp; omega
  by_cases h6 : i.val<112
  · convert n6 ⟨i.val-96,by omega⟩ using 2; dsimp; omega
  by_cases h7 : i.val<128
  · convert n7 ⟨i.val-112,by omega⟩ using 2; dsimp; omega
  by_cases h8 : i.val<144
  · convert n8 ⟨i.val-128,by omega⟩ using 2; dsimp; omega
  by_cases h9 : i.val<160
  · convert n9 ⟨i.val-144,by omega⟩ using 2; dsimp; omega
  by_cases h10 : i.val<176
  · convert n10 ⟨i.val-160,by omega⟩ using 2; dsimp; omega
  by_cases h11 : i.val<192
  · convert n11 ⟨i.val-176,by omega⟩ using 2; dsimp; omega
  · convert n12 ⟨i.val-192,by omega⟩ using 2; dsimp; omega
end E8E7Sp1InstantonComplex.Replay.QuartNum.ZeroFull
