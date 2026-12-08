import Lemmas.Q4SparseAdapter
import Lemmas.Q4CertSources
import Lemmas.ThreeFast
import Lemmas.ThreePairs
namespace E6Sp4InstantonComplex.Q4Replay
open ThreeRow
private def insertDigits (i : ℕ) (s : Fin 4) (a b c : ℕ) (v : ℤ) : ThreeEC.Row :=
  if s = 0 then (if i < a then [(i+42*(a+42*(b+42*c)),v)] else [])
  else if s = 1 then (if a < i ∧ i < b then [(a+42*(i+42*(b+42*c)),-v)] else [])
  else if s = 2 then (if b < i ∧ i < c then [(a+42*(b+42*(i+42*c)),v)] else [])
  else (if c < i then [(a+42*(b+42*(c+42*i)),-v)] else [])
private def insert4 (i : U) (s : Fin 4) (q : ℕ × ℤ) : ThreeEC.Row :=
  insertDigits i.val s (q.1%42) (q.1/42%42) (q.1/1764) q.2
private def pre4 (i : U) (qs : ThreeEC.Row) : ThreeEC.Row :=
  (List.ofFn (fun s : Fin 4 => qs.flatMap (insert4 i s))).flatten
def fastRow (d : Bool) (x : Q4Raw) : ThreeEC.Row :=
  let r := pre4 x.1 (fast3 (x.2.1,x.2.2)); if d then clipCode r else r
private def at4 (i : U) (s : Fin 4) (p : IncTuple 3 × ℤ) : Row (IncTuple 4) :=
  let f := s.insertNth (α:=fun _ => U) i p.1.val
  if h : StrictMono f then [(⟨f,h⟩,(-1:ℤ)^s.val*p.2)] else []
private theorem mono4 (f : Fin 4 → U) : StrictMono f ↔ f 0 < f 1 ∧ f 1 < f 2 ∧ f 2 < f 3 := by
  rw [Fin.strictMono_iff_lt_succ]; constructor
  · exact fun h => ⟨h 0,h 1,h 2⟩
  · rintro ⟨h0,h1,h2⟩ j; fin_cases j <;> assumption
private theorem at4eq (i : U) (s : Fin 4) (p : IncTuple 3 × ℤ) :
    encode (at4 i s p) = insert4 i s (key p.1,p.2) := by
  have K : key p.1 = (p.1.val 0).val+42*((p.1.val 1).val+42*(p.1.val 2).val) := by simp [key,pack,Fin.tail]
  have A : (p.1.val 0).val < 42 := (p.1.val 0).isLt
  have B : (p.1.val 1).val < 42 := (p.1.val 1).isLt
  have D0 : key p.1 % 42 = (p.1.val 0).val := key_zero p.1
  have D1 : key p.1 / 42 % 42 = (p.1.val 1).val := by omega
  have D2 : key p.1 / 1764 = (p.1.val 2).val := by omega
  simp only [insert4,D0,D1,D2]
  have hab := p.1.property (by decide : (0 : Fin 3)<1)
  have hbc := p.1.property (by decide : (1 : Fin 3)<2)
  unfold at4; dsimp only
  fin_cases s
  · have H : StrictMono ((0 : Fin 4).insertNth (α:=fun _ => U) i p.1.val) ↔ i < p.1.val 0 := by rw [mono4]; change i < p.1.val 0 ∧ p.1.val 0 < p.1.val 1 ∧ p.1.val 1 < p.1.val 2 ↔ _; simp [hab,hbc]
    split <;> rename_i hh
    · have h:=H.mp hh; simp [encode,insertDigits,h,key,pack,Fin.tail]; rfl
    · have h:=mt H.mpr hh; simp [encode,insertDigits,h]
  · have H : StrictMono ((1 : Fin 4).insertNth (α:=fun _ => U) i p.1.val) ↔ p.1.val 0 < i ∧ i < p.1.val 1 := by rw [mono4]; change p.1.val 0 < i ∧ i < p.1.val 1 ∧ p.1.val 1 < p.1.val 2 ↔ _; simp [hbc]
    split <;> rename_i hh
    · have h:=H.mp hh; simp [encode,insertDigits,h,key,pack,Fin.tail]; rfl
    · have h:=mt H.mpr hh; simp [encode,insertDigits,h]
  · have H : StrictMono ((2 : Fin 4).insertNth (α:=fun _ => U) i p.1.val) ↔ p.1.val 1 < i ∧ i < p.1.val 2 := by rw [mono4]; change p.1.val 0 < p.1.val 1 ∧ p.1.val 1 < i ∧ i < p.1.val 2 ↔ _; simp [hab]
    split <;> rename_i hh
    · have h:=H.mp hh; simp [encode,insertDigits,h,key,pack,Fin.tail]; rfl
    · have h:=mt H.mpr hh; simp [encode,insertDigits,h]
  · have H : StrictMono ((3 : Fin 4).insertNth (α:=fun _ => U) i p.1.val) ↔ p.1.val 2 < i := by rw [mono4]; change p.1.val 0 < p.1.val 1 ∧ p.1.val 1 < p.1.val 2 ∧ p.1.val 2 < i ↔ _; simp [hab,hbc]
    split <;> rename_i hh
    · have h:=H.mp hh; simp [encode,insertDigits,h,key,pack,Fin.tail]; rfl
    · have h:=mt H.mpr hh; simp [encode,insertDigits,h]
private theorem pre4eq (i : U) (qs : Row (IncTuple 3)) : pre4 i (encode qs) = encode (wedgeRow i qs) := by
  unfold pre4
  change _ = encode ((List.ofFn (fun s => qs.flatMap (at4 i s))).flatten)
  simp only [encode,List.map_flatten,List.map_ofFn,Function.comp_def,List.map_flatMap,List.flatMap_map]
  congr 1; apply congrArg List.ofFn; funext s; congr 1; funext q; exact (at4eq _ _ _).symm
attribute [local irreducible] fast3 row3 wedgeRow splitEntry pre4 pairs row2
private theorem rawRowEq (p : Q4Ix) : pre4 (p.1.val 0) (fast3 (p.1.val 1,p.2)) = encode (QuarticSparse.row p) := by
  rw [fast3_of (p.1.val 1,p.2) (pairs_eq p.2),pre4eq]; rfl
theorem row_correct (d : Bool) (p : Q4Ix) : fastRow d (q4Raw p) = ThreeRow.encode (QuarticSparse.out d p) := by
  cases d
  · exact rawRowEq p
  · exact (congrArg clipCode (rawRowEq p)).trans (clip_encode _)
end E6Sp4InstantonComplex.Q4Replay
