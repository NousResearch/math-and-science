import Lemmas.TrByRows
import Lemmas.OrbitAtoms
namespace E6Sp4InstantonComplex
open ThreeRow
private theorem coeff_atom' (l : List (IncTuple 2 × ℤ)) (t : IncTuple 2) : orbitCoeff (l.map atom) (t.val 0,t.val 1) = val l t := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    have he : (p.1.val 0,p.1.val 1) = (t.val 0,t.val 1) ↔ p.1=t := by constructor; intro h; apply Subtype.ext; funext j; fin_cases j; exact (Prod.mk.inj h).1; exact (Prod.mk.inj h).2; rintro h; rw [h]
    simp only [List.map_cons,orbitCoeff,val,List.sum_cons,atom,he] at *; rw [ih]
theorem table_splitEntry (g : Fin 36) (i j : Fin 42) (h : i < j) : orbitCoeff (pairs g) (i,j) = splitEntry g i j := by
  rw [pairs_eq]; exact (coeff_atom' _ (twoTuple i j h)).trans (row2_spec _ _)
def tblOrd (g : Fin 36) (i j : Fin 42) := if i < j then orbitCoeff (pairs g) (i,j) else if j < i then -orbitCoeff (pairs g) (j,i) else 0
def tblBlk (g : Fin 36) (i j : Fin 42) := tblOrd g (trLo i) (trLo j) + trD j * tblOrd g (trLo i) (trHi j) + trD i * tblOrd g (trHi i) (trLo j) + trD i * trD j * tblOrd g (trHi i) (trHi j)
def tblFast (g : Fin 36) (i j : Fin 42) := if i < j then let r := trSparseRaw g i j; let v := trSA g * tblBlk (trA g) i j + trSB g * tblBlk (trB g) i j; if trN g i j=0 then r == v else if trN g i j=2 then r == -v else r == 0 && v == 0 else true
theorem tblFast_eq (g i j) : tblFast g i j = trCheck g i j := by
  have h (g i j) : tblOrd g i j = trOrd g i j := by unfold tblOrd trOrd; split_ifs <;> simp_all [table_splitEntry]
  simp only [←trFast_eq,tblFast,trFast,trNum,tblBlk,trBlock,h]
end E6Sp4InstantonComplex
