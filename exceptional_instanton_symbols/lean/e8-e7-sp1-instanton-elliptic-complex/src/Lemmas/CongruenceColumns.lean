import Lemmas.DegreeTwoBridge
namespace E8E7Sp1InstantonComplex.Transport
open Literal
noncomputable section
private theorem ix_eta : ∀ i, ix (tneg i) (dneg i) (pairIx i) = i := by decide +kernel
private theorem idx1 : ∀ t d p, tneg (ix t d p) = t := by decide +kernel
private theorem idx2 : ∀ t d p, dneg (ix t d p) = d := by decide +kernel
private theorem idx3 : ∀ t d p, pairIx (ix t d p) = p := by decide +kernel
private theorem idxEq : ∀ a b c d p q, (ix a b p = ix c d q) ↔ a=c ∧ b=d ∧ p=q := by decide +kernel
private theorem col_ix : ∀ t d p s, colIx (ix t d p) s = ix s (if s then !d else d) p := by decide +kernel
private def mkVec (f : Bool → Bool → Fin 28 → ℂ) : CV := fun i => f (tneg i) (dneg i) (pairIx i)
private def forw (v : CV) : CV := mkVec fun t d p => if t then (if d then 1 else -1) * (v (ix false (!d) p) - Complex.I*v (ix true (!d) p)) else v (ix false d p) + Complex.I*v (ix true d p)
private def back (v : CV) : CV := mkVec fun t d p => let a := v (ix false d p); let b := (if d then -1 else 1) * v (ix true (!d) p); if t then (-Complex.I/2)*(a-b) else (a+b)/2
private theorem mkVec_ix (f) (t d p) : mkVec f (ix t d p) = f t d p := by simp [mkVec,idx1,idx2,idx3]
private theorem extVec {x y : CV} (h : ∀ t d p, x (ix t d p) = y (ix t d p)) : x=y := funext fun i => ix_eta i ▸ h (tneg i) (dneg i) (pairIx i)
def columns : CV ≃ₗ[ℂ] CV where
  toFun := forw
  invFun := back
  left_inv v := by apply extVec; intro t d p; cases t <;> cases d <;> simp [forw,back,mkVec_ix] <;> apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im] <;> ring
  right_inv v := by apply extVec; intro t d p; cases t <;> cases d <;> simp [forw,back,mkVec_ix] <;> apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im] <;> ring
  map_add' v w := by apply extVec; intro t d p; cases t <;> cases d <;> simp [forw,mkVec_ix] <;> ring
  map_smul' c v := by apply extVec; intro t d p; cases t <;> cases d <;> simp [forw,mkVec_ix] <;> ring
theorem columns_basis (r : Fin 112) : columns (cb r) = ∑ s : Bool, colVal r s • cb (colIx r s) := by
  rw [Fintype.sum_bool,←ix_eta r]; generalize tneg r = t; generalize dneg r = d; generalize pairIx r = p
  apply extVec; intro u e q
  cases t <;> cases d <;> cases u <;> cases e <;> by_cases hp : q=p <;> simp [columns,forw,mkVec_ix,colVal,col_ix,idx1,idx2,Pi.basisFun_apply,Pi.single_apply,idxEq,hp]
end
end E8E7Sp1InstantonComplex.Transport
