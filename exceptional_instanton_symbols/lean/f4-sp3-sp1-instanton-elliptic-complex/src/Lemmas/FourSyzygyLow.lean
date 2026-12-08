import Lemmas.FourSyzygyPart2a
import Lemmas.FourSyzygyPart2
import Lemmas.FourSyzygyPart2cd
import Lemmas.FourSyzygyPart2d
import Lemmas.FourSyzygyPart0
import Lemmas.FourSyzygyPart1
namespace F4Sp3Sp1InstantonComplex.FourSyz
private theorem slab {P : ℕ → Prop} {a b w n : ℕ} (h : ∀ j : Fin b, ∀ i : Fin w, P (a+w*j.val+i.val)) (lo : a ≤ n) (hi : n < a+w*b) (hw : 0<w) : P n := by
 let j : Fin b := ⟨(n-a)/w,(Nat.div_lt_iff_lt_mul hw).mpr (by rw [Nat.mul_comm b w]; omega)⟩
 let i : Fin w := ⟨(n-a)%w,Nat.mod_lt _ hw⟩
 have e : a+w*j.val+i.val=n := by dsimp [j,i]; have := Nat.div_add_mod (n-a) w; omega
 simpa only [e] using h j i
macro "segment" H:term : tactic => `(tactic| exact slab (P:=fun k => test k = true) $H (by omega) (by omega) (by decide))
theorem low (n : ℕ) (hn : n<5040) : test n := by
 by_cases e0 : n<2016
 · exact slab (P:=fun k => test k = true) (a:=0) (b:=8) (w:=252) (by simpa only [Nat.zero_add] using part0) (by omega) (by omega) (by decide)
 by_cases e1 : n<3024
 · segment part1
 by_cases e2 : n<3528
 · let i : Fin 504 := ⟨n-3024,by omega⟩; have e : 3024+i.val=n := by dsimp [i]; omega; 
   simpa only [e] using part2a i
 by_cases e3 : n<4032
 · segment part2b
 by_cases e4 : n<4536
 · segment part2c
 segment part2d
end F4Sp3Sp1InstantonComplex.FourSyz
