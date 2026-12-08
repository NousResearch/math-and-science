import Lemmas.AxisSparse
namespace E8E7Sp1InstantonComplex
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
private def allAt (q : Fin 9) := (List.finRange 136).all fun g => AxisSparse.go q g
private theorem h0 : allAt 0 = true := by decide +kernel
private theorem h1 : allAt 1 = true := by decide +kernel
private theorem h2 : allAt 2 = true := by decide +kernel
private theorem h3 : allAt 3 = true := by decide +kernel
private theorem h4 : allAt 4 = true := by decide +kernel
private theorem h5 : allAt 5 = true := by decide +kernel
private theorem h6 : allAt 6 = true := by decide +kernel
private theorem h7 : allAt 7 = true := by decide +kernel
private theorem h8 : allAt 8 = true := by decide +kernel
section
attribute [local irreducible] allAt
private theorem ha (q : Fin 9) : allAt q = true := by fin_cases q; exact h0; exact h1; exact h2; exact h3; exact h4; exact h5; exact h6; exact h7; exact h8
end
theorem axis_symmetry (k : ℕ) (m : Fin 112) : splitRank k (axis m) = splitRank k (axis 0) := AxisSparse.all_of_sparse (fun q g => List.all_eq_true.mp (show (List.finRange 136).all (AxisSparse.go q) = true from ha q) g (List.mem_finRange _)) k m
end E8E7Sp1InstantonComplex
