import Lemmas.QuarticSparseTrim
namespace E8So16InstantonComplex.QuarticSparse
open Sparse
/-- A cheap over-approximation of support; collisions only force a literal lookup. -/
def bucket (i : Fin Size) : ℕ := (i.val ^^^ (i.val >>> 7) ^^^ (i.val >>> 14) ^^^ (i.val >>> 21)*37) % 512
def bloom : Row Size → ℕ | [] => 0 | (i,_)::xs => (1 <<< bucket i) ||| bloom xs
lemma miss (x : Row Size) (i) (h : (bloom x).testBit (bucket i) = false) : val x i = 0 := by
  induction x with
  | nil => rfl
  | cons p l ih => obtain ⟨j,a⟩ := p; simp only [bloom,Nat.testBit_or,Nat.one_shiftLeft,Nat.testBit_two_pow,Bool.or_eq_false_iff,decide_eq_false_iff_not] at h; have ne : i≠j := fun e => h.1 (congrArg bucket e.symm); simp [val,ne,ih h.2]
structure Cache where
  row : Row Size
  bits : ℕ
  safe : ∀ i, bits.testBit (bucket i) = false → val row i = 0
def boxed (x : Row Size) : Cache := ⟨x,bloom x,miss x⟩
def atKey (x : Cache) (i : Fin Size) := if x.bits.testBit (bucket i) then val x.row i else 0
lemma at_ok (x i) : atKey x i = val x.row i := by unfold atKey; cases h : x.bits.testBit (bucket i) <;> simp [h,x.safe i]
def killCache (i : Fin Size) (p x : Cache) : Cache := let b := atKey x i; if b=0 then x else boxed (blend (atKey p i) (-b) x.row p.row)
lemma kill_ok (i p x) : (killCache i p x).row = kill i p.row x.row := by simp only [killCache,kill,at_ok]; split <;> rfl
def scan : List (Fin Size) → List Cache → Option ℕ
 | [], X => if X.all (fun a => a.row.isEmpty) then some 0 else none
 | i::s,X => match X.find? (fun p => atKey p i != 0) with
   | none => scan s X
   | some p => (scan s ((X.map (killCache i p)).filter (fun x => !x.row.isEmpty))).map Nat.succ
lemma scan_eq (s : List (Fin Size)) (X : List Cache) : scan s X = trimmed s (X.map Cache.row) := by
  induction s generalizing X with
  | nil => simp only [scan,trimmed,List.all_map,Function.comp_def]
  | cons i s ih =>
    rw [scan,trimmed,List.find?_map]; dsimp only [Function.comp_def]; simp only [← at_ok]
    cases h : X.find? (fun p => atKey p i != 0) with
    | none => exact ih _
    | some p => simp only [Option.map_some,ih,List.filter_map,List.map_map,Function.comp_def]; simp only [← kill_ok]
theorem scan_rank (d w p r) (h : scan p ((fastInput d w).map boxed) = some r) : ((quarticBlockZ d w).map (Int.cast : ℤ → ℂ)).rank = r := by apply trimmed_rank _ _ p; rw [scan_eq] at h; simpa [List.map_map,Function.comp_def,boxed] using h
end E8So16InstantonComplex.QuarticSparse
