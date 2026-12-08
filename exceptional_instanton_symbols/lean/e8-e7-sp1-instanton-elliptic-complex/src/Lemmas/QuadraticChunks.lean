import Lemmas.TwoCert
namespace E8E7Sp1InstantonComplex.QCert
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
def rowOK (g : G) := (List.finRange 136).all fun h => decide (score g h = if g=h then 16 else 0)
def chunk (k : Nat) := (List.range 8).all fun u => rowOK (Fin.ofNat 136 (8*k+u))
private theorem z0 : chunk 0 = true := by decide +kernel
private theorem z1 : chunk 1 = true := by decide +kernel
private theorem z2 : chunk 2 = true := by decide +kernel
private theorem z3 : chunk 3 = true := by decide +kernel
private theorem z4 : chunk 4 = true := by decide +kernel
private theorem z5 : chunk 5 = true := by decide +kernel
private theorem z6 : chunk 6 = true := by decide +kernel
private theorem z7 : chunk 7 = true := by decide +kernel
private theorem z8 : chunk 8 = true := by decide +kernel
private theorem z9 : chunk 9 = true := by decide +kernel
private theorem z10 : chunk 10 = true := by decide +kernel
private theorem z11 : chunk 11 = true := by decide +kernel
private theorem z12 : chunk 12 = true := by decide +kernel
private theorem z13 : chunk 13 = true := by decide +kernel
private theorem z14 : chunk 14 = true := by decide +kernel
private theorem z15 : chunk 15 = true := by decide +kernel
private theorem z16 : chunk 16 = true := by decide +kernel
private theorem chunk_all (k : Fin 17) : chunk k = true := by
  fin_cases k
  exact z0
  exact z1
  exact z2
  exact z3
  exact z4
  exact z5
  exact z6
  exact z7
  exact z8
  exact z9
  exact z10
  exact z11
  exact z12
  exact z13
  exact z14
  exact z15
  exact z16
 theorem dual_cert (g h : G) : score g h = (if g=h then 16 else 0) := by
  have H := chunk_all ⟨g.val/8,by omega⟩
  have he := List.all_eq_true.mp (show (List.range 8).all _ = true from H) (g.val%8) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  have hx : Fin.ofNat 136 (8 * (g.val / 8) + g.val % 8) = g := by apply Fin.ext; change _ % 136 = _; rw [Nat.div_add_mod, Nat.mod_eq_of_lt g.isLt]
  change rowOK (Fin.ofNat 136 (8 * (g.val / 8) + g.val % 8)) = true at he
  rw [hx] at he
  exact of_decide_eq_true (List.all_eq_true.mp (show (List.finRange 136).all _ = true from he) h (by simp))
end E8E7Sp1InstantonComplex.QCert
