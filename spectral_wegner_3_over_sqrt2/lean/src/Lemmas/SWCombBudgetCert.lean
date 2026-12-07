import Lemmas.SWSeparators
import Lemmas.SWRayleigh
open SpectralWegner3Sqrt2 SimpleGraph
open scoped Classical
namespace SWComb

def nextSite {L : ℕ} (i : Fin L) : Fin L := ⟨if i.val+1 < L then i.val+1 else 0, by split <;> omega⟩
def prevSite {L : ℕ} (i : Fin L) : Fin L := ⟨if i.val=0 then L-1 else i.val-1, by split <;> omega⟩
theorem steps {L : ℕ} (hL : 3 ≤ L) (i o : Fin L) :
  nextSite i ≠ prevSite i ∧ swCirc L i.val (nextSite i).val = 1 ∧ swCirc L i.val (prevSite i).val = 1 ∧
  swCirc L (nextSite i).val o.val ≤ swCirc L i.val o.val + 1 ∧ swCirc L (prevSite i).val o.val ≤ swCirc L i.val o.val + 1 ∧
  (i ≠ o → swCirc L i.val o.val = swCirc L (nextSite i).val o.val+1 ∨ swCirc L i.val o.val = swCirc L (prevSite i).val o.val+1) := by
  have hi := i.isLt
  have ho := o.isLt
  simp only [nextSite,prevSite,Ne,Fin.ext_iff,swCirc]; split_ifs <;> omega

variable {L n : ℕ} {h : Fin L → ℕ} {G : SimpleGraph (Fin n)}
def ns (M : SWModel G L h) (i : Fin L) (t : ℕ) (ht : t ≤ h i) := M.coord.symm ⟨i,⟨t,by omega⟩⟩
@[simp] theorem siteNs (M : SWModel G L h) (i : Fin L) (t : ℕ) (ht : t ≤ h i) : (M.coord (ns M i t ht)).1 = i := congrArg Sigma.fst (M.coord.apply_symm_apply _)
@[simp] theorem depNs (M : SWModel G L h) (i : Fin L) (t : ℕ) (ht : t ≤ h i) : (M.coord (ns M i t ht)).2.val = t := congrArg (fun v : Σ i : Fin L, Fin (h i+1) => v.2.val) (M.coord.apply_symm_apply _)
theorem baseEdge (M : SWModel G L h) {i j : Fin L} (d : swCirc L i.val j.val=1) : G.Adj (ns M i 0 (Nat.zero_le _)) (ns M j 0 (Nat.zero_le _)) := by
  have ne : i ≠ j := by rintro rfl; simp [swCirc] at d
  apply dist_eq_one_iff_adj.mp
  rw [M.dist]; simp only [siteNs,depNs,ite_eq_right ne,d,Nat.zero_add]
theorem pathEdge (M : SWModel G L h) {i : Fin L} {t s : ℕ} {ht : t ≤ h i} {hs : s ≤ h i} (d : t+1=s ∨ s+1=t) : G.Adj (ns M i t ht) (ns M i s hs) := by
  apply dist_eq_one_iff_adj.mp
  rw [M.dist]; simp only [siteNs,depNs,ite_true,Nat.dist]; omega

noncomputable def weights (l : List ℕ) (t : ℕ) : ℝ := ((l[t]?.getD 0 : ℕ) : ℝ) / 100000
theorem wnon (l : List ℕ) (t : ℕ) : 0 ≤ weights l t := by unfold weights; positivity
theorem wzero (l : List ℕ) (t : ℕ) (h : l.length ≤ t) : weights l t = 0 := by simp [weights, List.getElem?_eq_none h]
end SWComb
open SWComb

theorem swCombBudgetCert (B : ℕ) (hB : B=2 ∨ B=3 ∨ B=4) : ∃ (q : ℝ) (w : ℕ → ℝ), 0<q ∧ q≤1 ∧ swZ B*q ≤ 1+q*q ∧ w 0=1 ∧ (∀ t, 0≤w t) ∧ swZ B < 2*q+w 1 ∧ (∀ t, 0<t → t≤B → swZ B*w t ≤ w (t-1)+w (t+1)) ∧ (∀ t, B<t → w t=0) := by
  rcases hB with rfl|rfl|rfl
  · refine ⟨462/625, weights [100000,61953,29606], ?_,?_,?_,?_,wnon _,?_,?_,?_⟩
    all_goals first | (intro t ht hb; interval_cases t <;> norm_num [weights,swZ]) | (intro t ht; exact wzero _ _ ht) | norm_num [weights,swZ]
  · refine ⟨3611/5000, weights [100000,66924,40996,19447], ?_,?_,?_,?_,wnon _,?_,?_,?_⟩
    all_goals first | (intro t ht hb; interval_cases t <;> norm_num [weights,swZ]) | (intro t ht; exact wzero _ _ ht) | norm_num [weights,swZ]
  · refine ⟨1427/2000, weights [100000,68912,45749,27848,13150], ?_,?_,?_,?_,wnon _,?_,?_,?_⟩
    all_goals first | (intro t ht hb; interval_cases t <;> norm_num [weights,swZ]) | (intro t ht; exact wzero _ _ ht) | norm_num [weights,swZ]
