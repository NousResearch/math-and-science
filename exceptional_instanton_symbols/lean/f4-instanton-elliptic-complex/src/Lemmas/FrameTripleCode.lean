import Lemmas.FrameTripleTrace
namespace F4InstantonComplex.FrameCert
abbrev IJK := Fin 26 × Fin 26 × Fin 26
def triGrade (v : IJK) := deg v.1 ^^^ deg v.2.1 ^^^ deg v.2.2
def tripleList : List IJK := allPairs.flatMap (fun p => ((List.finRange 26).filter (p.2 < ·)).map fun k => (p.1,p.2,k))
def g3 (h : ℕ) := tripleList.filter (fun v => triGrade v = h)
def co3 (p q : IJK) : ℚ :=
  let (i,j,k) := p; let (a,b,c) := q
  (if i=a then coeff (j,k) (b,c) else 0) -(if j=a then coeff (i,k) (b,c) else 0) +(if k=a then coeff (i,j) (b,c) else 0)
  -(if i=b then coeff (j,k) (a,c) else 0) +(if j=b then coeff (i,k) (a,c) else 0) -(if k=b then coeff (i,j) (a,c) else 0)
  +(if i=c then coeff (j,k) (a,b) else 0) -(if j=c then coeff (i,k) (a,b) else 0) +(if k=c then coeff (i,j) (a,b) else 0)
def blockTrace3 (h : ℕ) : ℚ := let l := g3 h; (l.map fun p => 32 * co3 p p - (l.map fun q => co3 p q * co3 q p).sum).sum
def code3 (p : IncTuple 3) : IJK := (p.val 0,p.val 1,p.val 2)
theorem grade_code3 (p) : triGrade (code3 p) = grade p := by simp [grade,triGrade,code3,deg,List.ofFn_succ]
theorem co3_spec (p q : IncTuple 3) : co3 (code3 p) (code3 q) = ratFrame3 p q := by
  have negI (P : Prop) [Decidable P] (x : ℚ) : (if P then -x else 0) = -(if P then x else 0) := by by_cases h : P <;> simp [h]
  simp only [ratFrame3, Fin.sum_univ_three, fast_spec,cut,Function.comp_apply,code3,co3,coeff]
  norm_num [Fin.succAbove,negI]; simp only [sub_eq_add_neg,add_assoc]; rfl
end F4InstantonComplex.FrameCert
