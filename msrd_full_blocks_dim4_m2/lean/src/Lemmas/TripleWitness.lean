import Lemmas.HolePairBudget
import Lemmas.HermitianNetCount
import Lemmas.SRCarrierNetBranch
import Lemmas.SRPairNoBranch
def SRwitness (F K : Type) [Field F] [Fintype F] [Field K] [Algebra F K] (a b : Fˣ → K) : Prop :=
  ∀ e : Fin 3 ↪ Fˣ, ∃ l : Fin 3 → Fˣ,
    let L := fun i => algebraMap F K (l i : F)
    let r := fun i => algebraMap F K (e i : F)
    let N := fun (x : K) => x^(Fintype.card F+1)
    let R := ∑ i, L i*r i
    let U := ∑ i, L i
    let C := ∑ i, L i*r i*a (e i)
    let D := ∑ i, L i*b (e i)
    let E := ∑ i, L i*(N (b (e i))-r i*N (a (e i)))
    (R=0 ∧ C=0 ∧ U*E=N D) ∨ (U=0 ∧ D=0 ∧ (-R)*E=N C)
def SRflat (F K : Type) [Field F] [Field K] [Algebra F K] {I : Type} (b : I → K) : Prop := ∃ u v : K, ∀ i, ∃ x : F, b i=u+v*algebraMap F K x

theorem srWitness (F K : Type) [Field F] [Fintype F] [Field K] [Fintype K] [Algebra F K] (hd : Module.finrank F K = 2) (a b : Fˣ → K) (hg : SRgood F K a b) : SRwitness F K a b := by
  classical
  intro e
  obtain ⟨l,hl,H⟩ := srCarrierNetBranch F K hd a b hg e
  have diff (i j : Fin 3) (hij : i≠j) : ¬(a (e i)=a (e j) ∧ b (e i)=b (e j)) := by
    rintro ⟨h1,h2⟩
    obtain ⟨z,hz⟩ := FiniteField.norm_surjective F K (e i:F)
    exact hg.1 _ _ (e.injective.ne hij) z ((srQuadNormMap F K hd _).symm.trans (congrArg _ hz)) (by rw [h1,h2])
  have pair (i j : Fin 3) (hij : i≠j) (h : l i≠0 ∨ l j≠0) := srPairNoBranch F K hd (e i:F) (e j:F) (l i) (l j) (e i).ne_zero (e j).ne_zero h (a (e i)) (b (e i)) (a (e j)) (b (e j)) (diff i j hij)
  have nz (i : Fin 3) : l i ≠ 0 := by
    intro hi
    have nh : ¬(l 0=0 ∧ l 1=0 ∧ l 2=0) := by rintro ⟨h0,h1,h2⟩; apply hl; ext k; fin_cases k <;> assumption
    simp only [srBranch,Function.comp_apply,Fin.sum_univ_three] at H
    fin_cases i
    · change l 0=0 at hi
      have hp := pair 1 2 (by decide) (by tauto)
      simp only [hi,zero_mul,map_zero,zero_add] at H; tauto
    · change l 1=0 at hi
      have hp := pair 0 2 (by decide) (by tauto)
      simp only [hi,zero_mul,map_zero,add_zero] at H; tauto
    · change l 2=0 at hi
      have hp := pair 0 1 (by decide) (by tauto)
      simp only [hi,zero_mul,map_zero,add_zero] at H; tauto
  refine ⟨fun i => Units.mk0 (l i) (nz i),?_⟩
  dsimp only [Units.val_mk0]
  simp only [srBranch,Function.comp_apply,map_mul] at H
  rcases H with ⟨hr,hc,he⟩|⟨hu,hd',he⟩
  · left; refine ⟨?_,hc,?_⟩
    · simpa only [map_sum,map_mul,map_zero] using congrArg (algebraMap F K) hr
    · simpa only [map_sum,map_mul,map_sub,srQuadNormMap F K hd] using congrArg (algebraMap F K) he
  · right; refine ⟨?_,hd',?_⟩
    · simpa only [map_sum,map_zero] using congrArg (algebraMap F K) hu
    · simpa only [map_sum,map_mul,map_sub,map_neg,srQuadNormMap F K hd] using congrArg (algebraMap F K) he
