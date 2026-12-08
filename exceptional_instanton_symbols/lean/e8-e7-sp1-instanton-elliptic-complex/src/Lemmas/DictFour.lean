import Lemmas.DictCartan
namespace E8E7Sp1InstantonComplex.Transport.Dict
open Literal
def fourS (k : Fin 35) := canon35.getD k.val [0,1,2,3]
def fourSign (k : Fin 35) := invSign (fourS k) (compList (fourS k))
private theorem fourCert : ∀ k : Fin 35, compList (compList (fourS k)) = fourS k ∧ invSign (compList (fourS k)) (fourS k) = fourSign k := by decide +kernel
theorem sgPM (k : Fin 35) : fourSign k = 1 ∨ fourSign k = -1 := by revert k; decide +kernel
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000 in
theorem four35 (a b : G) (k : Fin 35) (ea : a.val=63+2*k.val) (eb : b.val=64+2*k.val) : PairOp a b (fourSign k) := by
  have a0 : a.val < 133 := by omega
  have b0 : b.val < 133 := by omega
  have a1 : ¬ a.val < 7 := by omega
  have b1 : ¬ b.val < 7 := by omega
  have a2 : ¬ a.val < 63 := by omega
  have b2 : ¬ b.val < 63 := by omega
  have da : (a.val-63)/2 = k.val := by omega
  have db : (b.val-63)/2 = k.val := by omega
  have ma : (a.val-63)%2 = 0 := by omega
  have mb : (b.val-63)%2 = 1 := by omega
  obtain ⟨hc,hswap⟩ := fourCert k
  have hpm := sgPM k
  simp [fourSign,fourS] at hc hswap hpm
  intro i j
  refine onIx (P := fun i j => e7sp1Complex a i j = (splitOp a i j - fourSign k * splitOp b i j, 0) ∧ e7sp1Complex b i j = (0, splitOp a i j + fourSign k * splitOp b i j)) ?_ i j
  intro t d u e p q
  cases t <;> cases u <;> cases d <;> cases e <;> rcases hpm with hs|hs <;>
    simp [fourSign,fourS,e7sp1Complex,e7Entry56,splitOp,a0,b0,a1,b1,a2,b2,da,db,ma,mb,tIx,dIx,pIx,div_ix,mod_ix,small_ix56,mod_ix56,hc,hswap,hs]
end E8E7Sp1InstantonComplex.Transport.Dict
