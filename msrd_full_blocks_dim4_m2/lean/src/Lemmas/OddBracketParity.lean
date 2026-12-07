import Lemmas.BracketRow
import Lemmas.NormRowSign
import Lemmas.ParityContradiction

theorem srSeven (F K : Type) [Field F] [Fintype F] [Field K] [Fintype K] [Algebra F K] (hd : Module.finrank F K = 2) (hq : Fintype.card F % 4 = 3) (ht : 4 ≤ Fintype.card F) (U : Fin (Fintype.card F) → Submodule F (Fin 4 → K)) (h : SRWeights F K U) : False := by
  classical
  let m := Fintype.card F / 4
  have qm : Fintype.card F=4*m+3 := by dsimp [m]; omega
  let x (i) := (srBlockBasis U h i 0 : Fin 4 → K)
  let y (i) := (srBlockBasis U h i 1 : Fin 4 → K)
  let d (i j : Fin (Fintype.card F)) := if i=j then 1 else srBracket x y i j
  apply srParityContradiction hd m qm d (fun i j => by by_cases ij : i=j <;> simp [d,ij,Ne.symm, srBracket_symm x y i j]) (fun i => by simp [d])
  intro i
  obtain ⟨e,z,c,X,Y,nz,nb,hn,H⟩ := srBracketRow hd ht U h i
  have S := srNormRowSign hd m qm e z nz (fun j : {k // k≠i} => srBracket x y i j) c X Y nb hn H
  have E : (∏ j, d i j) = ∏ j : {k // k≠i}, srBracket x y i j := by
    symm; apply Fintype.prod_of_injective Subtype.val Subtype.val_injective
    · intro k hk; by_cases eq : i=k
      · simp [d,eq]
      · exact False.elim (hk ⟨⟨k,Ne.symm eq⟩,rfl⟩)
    · intro k; simp [d,Ne.symm k.property]
  rw [E]; exact S
