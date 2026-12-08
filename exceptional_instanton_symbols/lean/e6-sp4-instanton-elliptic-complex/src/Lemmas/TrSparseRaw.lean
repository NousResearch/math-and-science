import Lemmas.TrBaseCheck
namespace E6Sp4InstantonComplex
abbrev TrPair := ℕ × ℕ
abbrev TrTerm := List ℕ × ℤ × ℤ
def trAllActs := (List.range 8).flatMap (fun b => (List.range 8).map (fun a => (a,b)))
def trActs (g : Fin 36) := trAllActs.filter fun (a,b) => sp4Gen8 g a b != (0,0)
def trStep (g : Fin 36) (r c : TrTerm) (acc : ℤ) (p : TrPair) : ℤ :=
  let (sr,rr,ir) := r; let (sc,rc,ic) := c; let (a,b) := p; let (ga,gb) := sp4Gen8 g a b
  match replaceElem a b sc with
  | some (s',sg) => if s'=sr then acc + sg*(rr*(ga*rc-gb*ic)+ir*(ga*ic+gb*rc)) else acc
  | none => acc
def trSparseRaw (g : Fin 36) (i j : Fin 42) : ℤ := (basisTerms i).foldl (fun x r => (basisTerms j).foldl (fun y c => (trActs g).foldl (trStep g r c) y) x) 0
theorem trSparseRaw_eq (g : Fin 36) (i j : Fin 42) : trSparseRaw g i j = sp4RawInt g i j := by
  unfold trSparseRaw trActs trAllActs sp4RawInt
  congr 1; funext x r; rcases r with ⟨sr,rr,ir⟩
  congr 1; funext y c; rcases c with ⟨sc,rc,ic⟩
  rw [List.foldl_filter,List.foldl_flatMap]
  congr 1; funext z b; rw [List.foldl_map]
  congr 1; funext w a
  rcases he : sp4Gen8 g a b with ⟨u,v⟩; by_cases h : u=0 ∧ v=0
  · rcases h with ⟨rfl,rfl⟩; simp [he]
  · simp [he,h,trStep,Prod.ext_iff]; cases replaceElem a b sc with
    | none => rfl
    | some p => obtain ⟨m,s⟩ := p; rfl
end E6Sp4InstantonComplex
