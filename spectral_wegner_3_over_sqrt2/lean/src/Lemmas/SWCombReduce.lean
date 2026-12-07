import Lemmas.SWCombOriginalBudget
import Lemmas.SWCombGraph
open SWComb SpectralWegner3Sqrt2
open scoped Classical

theorem swCombReduce {k B a g : ℕ} (r : ℝ) (hz : swZ B ≤ r) (hg : 2*a+1 ≤ g) (spect : ∀ {N P : ℕ} (f : Fin P ↪ Fin N), 3 ≤ N → 1 ≤ P → g ≤ N → (∀ i j, i ≠ j → g ≤ swCirc N (f i).val (f j).val) → SpectralRadiusLe (graph (a:=a) f) (swZ B)) : swAdmits k r (swPairCap k a g) := by
  classical
  have zero : swAdmits k r 0 := by
    refine ⟨0,⊥,∅,?_,?_,by simp⟩
    · intro y; simp
    · intro u; exact Fin.elim0 u
  have take (N P : ℕ) (cond : 3 ≤ N ∧ 1 ≤ P) (fit : g*P ≤ N) (kind : N+4*a ≤ 2*k+1 ∨ (N+2*a ≤ 2*k+1 ∧ P%2=1)) : swAdmits k r (N+a*P) := by
    have gN : g ≤ N := (Nat.le_mul_of_pos_right _ cond.2).trans fit
    obtain ⟨f,_,gap,odd⟩ := swCombSites cond.2 fit (by omega)
    have spec := spect f cond.1 cond.2 gN gap
    refine ⟨_,graph f,Finset.univ,fun y => (spec y).trans (mul_le_mul_of_nonneg_right hz (Finset.sum_nonneg fun j _ => sq_nonneg _)),?_,by simp⟩
    intro u _ v _ hne
    obtain ⟨x,rfl⟩ := (label N P a).surjective u
    obtain ⟨y,rfl⟩ := (label N P a).surjective v
    obtain ⟨R,D⟩ := boundDist f cond.1 x y
    refine ⟨hne,R,D.trans ?_⟩
    have half (i j : Fin N) : 2*swCirc N i.val j.val ≤ N := by unfold swCirc; have := i.isLt; have := j.isLt; omega
    have lx (v : V N P a) : level v ≤ a := by cases v with
      | inl i => exact Nat.zero_le _
      | inr s => exact s.1.isLt
    rcases kind with h|⟨h,ho⟩
    · have := half (site f x) (site f y); have := lx x; have := lx y; omega
    · cases x with
      | inl i => have := half i (site f y); have := lx y; change 0+level y+swCirc N i.val _ ≤ k; omega
      | inr s => cases y with
        | inl j => have := half (f s.2) j; have := s.1.isLt; change (s.1.val+1)+0+swCirc N (f s.2).val j.val ≤ k; omega
        | inr t => have := odd ho s.2 t.2; have := s.1.isLt; have := t.1.isLt; change (s.1.val+1)+(t.1.val+1)+swCirc N (f s.2).val (f t.2).val ≤ k; omega
  let N := 2*k+1-4*a; let N' := 2*k+1-2*a; let t := N'/g; let P' := if t%2=1 then t else t-1
  have h1 : swAdmits k r (if 3 ≤ N ∧ 1 ≤ N/g then N+a*(N/g) else 0) := by
    split
    · next cond => exact take N (N/g) cond (Nat.mul_div_le _ _) (Or.inl (by dsimp [N] at *; omega))
    · exact zero
  have h2 : swAdmits k r (if 3 ≤ N' ∧ 1 ≤ P' then N'+a*P' else 0) := by
    split
    · next cond =>
        have le : P' ≤ t := by unfold P'; split; exact le_rfl; exact Nat.sub_le _ _
        have pp := cond.2
        apply take N' P' cond ((Nat.mul_le_mul_left g le).trans (Nat.mul_div_le _ _)) (Or.inr ⟨?_,?_⟩)
        · dsimp [N'] at *; omega
        · by_cases s : t%2=1
          · simpa only [P',ite_eq_left s] using s
          · simp only [P',ite_eq_right s] at pp ⊢; clear_value t; omega
    · exact zero
  have mx {x y : ℕ} (hx : swAdmits k r x) (hy : swAdmits k r y) : swAdmits k r (max x y) := by rcases le_total x y with h|h; simpa [max_eq_right h] using hy; simpa [max_eq_left h] using hx
  exact mx h1 h2
