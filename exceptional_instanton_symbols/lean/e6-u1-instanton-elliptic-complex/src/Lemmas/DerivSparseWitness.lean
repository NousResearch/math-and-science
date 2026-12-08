import Lemmas.DerivSparseColumns
namespace E6InstantonComplex.DSp
def clean (t : O) (v : Six) : Six := (dg t v.1,dg t v.2.1,dg t v.2.2.1,v.2.2.2)
def scol (p : DPair) (s : J) : Six := clean (pairGrade p ^^^ grade s) (col p s)
lemma scol_eval (p : DPair) (s : J) : liftV (pairGrade p ^^^ grade s) (scol p s) = (4:ℝ) • rawDOper p (rawDUnit s) := by
  rw [col_eval]; unfold scol; generalize col p s = v; generalize pairGrade p ^^^ grade s = t
  by_cases h : t=0 <;> ext <;> simp [liftV,unpackA,emb,mkW,clean,dg,h]
def weights (p : DPair) : List (Fin 52 × ℤ) := (List.finRange 52).filterMap fun i =>
  let q := derivPick i
  let n := dIntWeight i * (entry p.1 p.2 q.1 q.2 / 2)
  if n=0 then none else some (i,n)
def comb (l : List (Fin 52 × ℤ)) (s : J) : Six := (l.map fun z => z.2 • scol (derivPick z.1) s).sum
def good (p : DPair) := (∀ z ∈ weights p, pairGrade (derivPick z.1) = pairGrade p) ∧ ∀ s, (4:ℤ) • scol p s = comb (weights p) s
instance (p : DPair) : Decidable (good p) := by unfold good; infer_instance
set_option maxHeartbeats 60000000 in
/-- The nonzero pivot coefficients reconstruct every upper-triangular commutator column. -/
theorem coeffCert : ∀ a b : J, a < b → good (a,b) := by
  intro a; fin_cases a <;> decide +kernel
end E6InstantonComplex.DSp
