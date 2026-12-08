import Lemmas.StreamRun
open Lean Elab Term
namespace E8So16InstantonComplex.DelMedium
open Sparse QuarticSparse
def gen (k : ℕ) := ((List.finRange 120).drop k).take 30
def part (d : Bool) (w : Weight 4) (k : ℕ) := (gen k).flatMap (runGen d w)
theorem parts (d : Bool) (w : Weight 4) : fastInput d w = part d w 0 ++ part d w 30 ++ part d w 60 ++ part d w 90 := by
  have h : List.finRange 120 = gen 0 ++ gen 30 ++ gen 60 ++ gen 90 := by decide +kernel
  unfold fastInput; rw [h]; simp only [List.flatMap_append,part]
elab "dmLiteral " c:num k:num : term => return toExpr (part true (deletedDecode8 c.getNat) k.getNat)
private def pivot (r : Row Size) (l : List Cache) : Fin Size :=
  ((r.map fun q => (q.1, l.countP (fun p => atKey p q.1 != 0))).mergeSort (fun a b => a.2 ≤ b.2)).head!.1
private def keys : ℕ → List Cache → List (Fin Size)
  | 0, _ => []
  | t+1, l => match l.find? (fun p => !p.row.isEmpty) with
    | none => []
    | some p => let i := pivot p.row l; i :: keys t ((l.map (killCache i p)).filter (fun x => !x.row.isEmpty))
elab "dmKeys " c:num : term => return toExpr (keys 280 ((fastInput true (deletedDecode8 c.getNat)).map boxed))
end E8So16InstantonComplex.DelMedium
