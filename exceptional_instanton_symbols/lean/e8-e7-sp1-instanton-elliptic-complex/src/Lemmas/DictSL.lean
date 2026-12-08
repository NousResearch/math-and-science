import Lemmas.DictCartan
namespace E8E7Sp1InstantonComplex.Transport.Dict
open Literal
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false
theorem sl28 (a b : G) (k : Fin 28) (ea : a.val=7+2*k.val) (eb : b.val=8+2*k.val) : PairOp a b 1 := by
  have a0 : a.val < 133 := by omega
  have b0 : b.val < 133 := by omega
  have a1 : ¬ a.val < 7 := by omega
  have b1 : ¬ b.val < 7 := by omega
  have a2 : a.val < 63 := by omega
  have b2 : b.val < 63 := by omega
  have da : (a.val-7)/2 = k.val := by omega
  have db : (b.val-7)/2 = k.val := by omega
  have ma : (a.val-7)%2 = 0 := by omega
  have mb : (b.val-7)%2 = 1 := by omega
  intro i j
  refine onIx (P := fun i j => e7sp1Complex a i j = (splitOp a i j - 1 * splitOp b i j, 0) ∧ e7sp1Complex b i j = (0, splitOp a i j + 1 * splitOp b i j)) ?_ i j
  intro t d u e p q
  have h1 := sl_transpose k p q
  have h2 := sl_transpose k q p
  simp [pairOf] at h1 h2
  cases t <;> cases u <;> cases d <;> cases e <;> simp [e7sp1Complex,e7Entry56,splitOp,a0,b0,a1,b1,a2,b2,da,db,ma,mb,tIx,dIx,pIx,div_ix,mod_ix,small_ix56,mod_ix56] <;> omega
end E8E7Sp1InstantonComplex.Transport.Dict
