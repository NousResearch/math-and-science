import Lemmas.WitnessTriangle
import Lemmas.NormalizeGood
import Lemmas.SwapGood
import Lemmas.SingularLift
import Lemmas.BinaryFiberBound

private theorem srNonflatPencil (F K : Type) [Field F] [Fintype F] [Field K] [Fintype K] [Algebra F K] (hd : Module.finrank F K = 2) (hq : 5 < Fintype.card F) (a b : Fˣ → K) (hg : SRgood F K a b) (hb : ¬SRflat F K b) : ∀ i j, a i=a j := by
  classical
  have W := srWitness F K hd a b hg
  have cover (i j : Fˣ) (ij : i≠j) (k:Fˣ) : srOn (F:=F) (a i) (a j) (a k) := by
    by_contra hk
    have hb' : ¬∀ n, srOn (F:=F) (b i) (b j) (b n) := fun H => hb ⟨b i,b j-b i,H⟩
    obtain ⟨n,hn⟩ := Classical.not_forall.mp hb'
    have tri := srWitnessTriangle a b W i j
    have an := ((tri n ij).resolve_right hn).1
    have bk := (tri k ij).resolve_left (fun H => hk H.1)
    have Ai : srOn (F:=F) (a i) (a j) (a i) := ⟨0,by simp⟩
    have Bi : srOn (F:=F) (b i) (b j) (b i) := ⟨0,by simp⟩
    have ik : i ≠ k := fun e => hk (e ▸ Ai)
    rcases srWitnessTriangle a b W i k n ik with ⟨_,bad⟩|bad
    · exact hk (srOn_join Ai an bad)
    · exact hn (srOn_join Bi bk bad)
  by_contra nc
  have ha : Function.Injective a := by
    intro i j h; by_contra ij
    apply nc; intro k m
    have H (t : Fˣ) : a t=a i := by obtain ⟨s,hs⟩ := cover i j ij t; simpa [h] using hs
    exact (H k).trans (H m).symm
  obtain ⟨i,ni⟩ := Classical.not_forall.mp nc
  obtain ⟨j,hij⟩ := Classical.not_forall.mp ni
  have ij : i≠j := fun e => hij (congrArg a e)
  let v := a j-a i
  have hv : v ≠ 0 := sub_ne_zero.mpr (Ne.symm hij)
  choose x hx using (fun k => cover i j ij k)
  let p (i:Fˣ) := b i/v
  have inj : Function.Injective x := by intro m n e; apply ha; rw [hx m,hx n,e]
  have hp : ¬SRflat F K p := by
    rintro ⟨u,d,hh⟩; apply hb; refine ⟨u*v,d*v,fun s => ?_⟩
    obtain ⟨t,ht⟩ := hh s; change b s/v = _ at ht
    exact ⟨t,by rw [(div_eq_iff hv).mp ht]; ring⟩
  have g := srNormalizeGood a b hg (a i) v hv x hx
  have w := srWitness F K hd _ _ g
  obtain ⟨A,B,C,D,E,nz,disc,anis,eqn⟩ := srSingularLift F K hd x p inj hp (srSlopeCocycle F K hd x p inj hp w)
  exact (not_le_of_gt hq) (srBinaryFiber A B C D E nz disc anis (fun r => ⟨_,eqn r⟩))

theorem srPlaneDichotomy (F K : Type) [Field F] [Fintype F] [Field K] [Fintype K] [Algebra F K] (hd : Module.finrank F K = 2) (hq : 5 < Fintype.card F) (a b : Fˣ → K) (hg : SRgood F K a b) : (∀ i j, a i=a j) ∨ (∀ i j, b i=b j) ∨ (SRflat F K a ∧ SRflat F K b) := by
  by_cases hb : SRflat F K b
  · by_cases ha : SRflat F K a
    · exact Or.inr (Or.inr ⟨ha,hb⟩)
    · have hp : ¬SRflat F K (fun i : Fˣ => a i⁻¹) := by
        rintro ⟨u,v,h⟩; exact ha ⟨u,v,fun i => by simpa using h i⁻¹⟩
      have H := srNonflatPencil F K hd hq _ _ (srSwapGood a b hg) hp
      exact Or.inr (Or.inl (fun i j => by simpa using H i⁻¹ j⁻¹))
  · exact Or.inl (srNonflatPencil F K hd hq a b hg hb)
