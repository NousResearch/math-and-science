import Lemmas.CongruencePull
import Lemmas.CompactSkew
namespace E8E7Sp1InstantonComplex.Transport.Dict
open Literal
abbrev G := Fin 136
abbrev X := Fin 112
def SingleOp (g : G) : Prop := ∀ i j : X, e7sp1Complex g i j = (0, splitOp g i j)
def PairOp (a b : G) (s : ℤ) : Prop := ∀ i j : X, e7sp1Complex a i j = (splitOp a i j - s * splitOp b i j, 0) ∧ e7sp1Complex b i j = (0, splitOp a i j + s * splitOp b i j)
theorem etaIx : ∀ i, ix (tneg i) (dneg i) (pairIx i) = i := by decide +kernel
theorem tIx : ∀ t d p, tneg (ix t d p) = t := by decide +kernel
theorem dIx : ∀ t d p, dneg (ix t d p) = d := by decide +kernel
theorem pIx : ∀ t d p, pairIx (ix t d p) = p := by decide +kernel
theorem ixEq (t d u e : Bool) (p q : Fin 28) : ix t d p = ix u e q ↔ t=u ∧ d=e ∧ p=q := by
  constructor
  · intro h; exact ⟨by simpa only [tIx] using congrArg tneg h, by simpa only [dIx] using congrArg dneg h, by simpa only [pIx] using congrArg pairIx h⟩
  · rintro ⟨rfl,rfl,rfl⟩; rfl
theorem onIx {P : X → X → Prop} (h : ∀ t d u e p q, P (ix t d p) (ix u e q)) (i j : X) : P i j := by
  simpa only [etaIx] using h (tneg i) (dneg i) (tneg j) (dneg j) (pairIx i) (pairIx j)
set_option maxHeartbeats 1500000 in
theorem cartan (g : G) (hg : g.val < 7) : SingleOp g := by
  have h0 : g.val < 133 := by omega
  intro i j
  refine onIx (P := fun r c => e7sp1Complex g r c = (0, splitOp g r c)) ?_ i j
  intro t d u e p q
  rcases HP : pairOf p with ⟨p1,p2⟩
  cases t <;> cases u <;> cases d <;> cases e <;> by_cases he : p=q <;> simp [e7sp1Complex,e7Entry56,splitOp,h0,hg,div_ix,mod_ix,small_ix56,mod_ix56,eq_ix56,tIx,dIx,pIx,ixEq,he]
end E8E7Sp1InstantonComplex.Transport.Dict
