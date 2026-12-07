import Lemmas.SRArrowLow
import Lemmas.SRNetLow
open scoped Classical
noncomputable section
variable (F K : Type) [Field F] [Fintype F] [Field K] [Fintype K] [Algebra F K]
local notation "N" => Algebra.norm F (S:=K)
local notation "φ" => algebraMap F K
local notation "σ" => FiniteField.frobeniusAlgHom F K
local notation "q" => (Fintype.card F:ℤ)

def srBranch (r : Fin 3 → F) (a b : Fin 3 → K) (l : Fin 3 → F) : Prop :=
  let R := ∑ i, l i*r i
  let U := ∑ i, l i
  let C := ∑ i, φ (l i*r i)*a i
  let D := ∑ i, φ (l i)*b i
  let E := ∑ i, l i*(N (b i)-r i*N (a i))
  (R=0 ∧ C=0 ∧ U*E=N D) ∨ (U=0 ∧ D=0 ∧ (-R)*E=N C)

theorem srCarrierNetBranch (hd : Module.finrank F K=2) (a b : Fˣ → K) (hg : SRgood F K a b) (e : Fin 3 ↪ Fˣ) : ∃ l : Fin 3 → F, l ≠ 0 ∧ srBranch F K (fun i => (e i:F)) (a ∘ e) (b ∘ e) l := by
  let r (i : Fin 3) : F := e i
  let A := a ∘ e
  let B := b ∘ e
  let H (i : Fin 3) := srCarrierHerm F K a b (e i)
  let R (l : Fin 3 → F) := ∑ i, l i*r i
  let U (l : Fin 3 → F) := ∑ i, l i
  let C (l : Fin 3 → F) := ∑ i, φ (l i*r i)*A i
  let D (l : Fin 3 → F) := ∑ i, φ (l i)*B i
  let E (l : Fin 3 → F) := ∑ i, l i*(N (B i)-r i*N (A i))
  have normneg (x : K) : N (-x)=N x := by rw [show -x = φ (-1)*x by simp,map_mul,Algebra.norm_algebraMap,hd]; ring
  have eqn (l : Fin 3 → F) : srNetScore F K H l = srArrowMass F K (-(R l)) (U l) (E l) (-(C l)) (D l) := by
    apply Finset.sum_congr rfl; intro t _; apply Finset.sum_congr rfl; intro y _; apply Finset.sum_congr rfl; intro x _; apply congrArg (srDelta F)
    apply (φ).injective
    simp only [H,srCarrierHerm,srArrow,R,U,E,C,D,A,B,r,Function.comp_apply,Fin.sum_univ_three,map_add,map_sub,map_neg,map_mul,srQuadNormMap F K hd,srTraceLift F K hd,pow_succ,←FiniteField.frobeniusAlgHom_apply F K,map_sub,map_neg,map_mul,map_add,AlgHom.commutes,srConjConj F K hd]; ring
  have hn (x y t : K) : (∀ i, H i x y t=0) ↔ x=0 ∧ y=0 ∧ t=0 := by
    constructor
    · exact srHermitianBaseFree F K hd a b hg e
    · rintro ⟨rfl,rfl,rfl⟩ i; simp [H,srCarrierHerm]
  let s : Fin 3 → F := ![1,0,0]
  have hs : s ≠ 0 := by intro h; simpa [s] using congrFun h 0
  have hhi : -(q^3)*(q-1)<srNetScore F K H s := by
    rw [eqn,srArrowEval F K hd]
    have hr : r 0 ≠ 0 := Units.ne_zero _
    have nm : N (-(φ (r 0)*A 0))=r 0^2*N (A 0) := by rw [normneg,map_mul,Algebra.norm_algebraMap,hd]
    have hz : (N (B 0)-r 0*N (A 0))- (r 0^2*N (A 0))/(-r 0)-N (B 0)=0 := by field_simp [hr]; ring
    simp [R,U,E,C,D,s,Fin.sum_univ_three,srGaussFactor,hr,nm,hz]; have hq : 1<q := by exact_mod_cast Fintype.one_lt_card (α:=F)
    nlinarith only [mul_pos (show 0<q^3 by positivity) (show 0<q-1 by omega),mul_pos (show 0<q^4 by positivity) (show 0<q-1 by omega)]
  obtain ⟨l,hl,hlo⟩ := srNetLow F K hd H hn s hs hhi
  rw [eqn] at hlo
  have out := srArrowLow F K hd (-(R l)) (U l) (E l) (-(C l)) (D l) hlo
  exact ⟨l,hl,by simpa only [srBranch,R,U,E,C,D,r,A,B,neg_eq_zero,normneg] using out⟩
