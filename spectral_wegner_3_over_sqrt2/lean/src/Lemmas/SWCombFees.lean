import Lemmas.SWCombEdgeBudget
import Lemmas.SWCombDirectional
import Lemmas.SWCombTable
open SimpleGraph SpectralWegner3Sqrt2
open scoped Classical
namespace SWComb
noncomputable def fee {N P a : ℕ} (f : Fin P ↪ Fin N) (d : Fin N → ℕ) (A K : ℕ → ℝ) : V N P a → V N P a → ℝ
 | .inl i, .inl j => if nextSite i=j then A (d j) else if nextSite j=i then 1/A (d i) else 0
 | .inl i, .inr (s,j) => if s.val=0 then if i=f j then K 0 else 0 else 0
 | .inr (s,j), .inl i => if s.val=0 then if i=f j then 1/K 0 else 0 else 0
 | .inr (s,i), .inr (t,j) => if i=j then (if s.val+1=t.val then K t.val else if t.val+1=s.val then 1/K s.val else 0) else 0
theorem uniqueNext {N : ℕ} (i j : Fin N) : nextSite i=j ↔ i=prevSite j := by
  have hi := i.isLt; have hj := j.isLt; simp only [nextSite,prevSite,Fin.ext_iff]; split_ifs <;> omega
private theorem cycleAlt {N : ℕ} (hn : 3≤N) (i j : Fin N) : swCirc N i.val j.val=1 ↔ (nextSite i=j ∨ nextSite j=i) := by
  have hi := i.isLt; have hj := j.isLt; simp only [nextSite,Fin.ext_iff,swCirc]; split_ifs <;> omega
theorem notReturn {N : ℕ} (hn : 3≤N) (i j : Fin N) (h : nextSite i=j) : nextSite j ≠ i := by
  intro H; exact (steps hn i i).1 (h.trans ((uniqueNext j i).mp H))

theorem feeProperties {N P a : ℕ} (f : Fin P ↪ Fin N) (d : Fin N → ℕ) (A K : ℕ → ℝ) (hA : ∀ t,0<A t) (hK : ∀ t<a,0<K t) (hN : 3≤N) (u v : V N P a) : (edge f u v → 0 < fee f d A K u v ∧ fee f d A K u v*fee f d A K v u=1) ∧ (¬edge f u v → fee f d A K u v=0) := by
  cases u with
  | inl i => cases v with
    | inl j =>
      simp only [edge,fee,cycleAlt hN]; by_cases H : nextSite i=j
      · simp [H,notReturn hN i j H,hA,(hA _).ne']
      · by_cases S : nextSite j=i <;> simp [H,S,hA,(hA _).ne']
    | inr v => rcases v with ⟨s,j⟩; simp only [edge,fee]; by_cases H : s.val=0 <;> by_cases J : i=f j <;> simp [H,J,hK 0 (by omega : 0<a),(hK 0 (by omega : 0<a)).ne']
  | inr u => rcases u with ⟨s,i⟩; cases v with
    | inl j => simp only [edge,fee]; by_cases H : s.val=0 <;> by_cases J : j=f i <;> simp [H,J,hK 0 (by omega : 0<a),(hK 0 (by omega : 0<a)).ne']
    | inr v =>
      rcases v with ⟨t,j⟩; simp only [edge,fee]
      by_cases E : i=j
      · subst j; simp only [ite_true,true_and]
        by_cases H : s.val+1=t.val
        · have J : t.val+1 ≠ s.val := by omega
          simp [H,J,(hK _ t.isLt).ne',hK _ t.isLt]
        · by_cases J : t.val+1=s.val <;> simp [H,J,hK _ s.isLt,(hK _ s.isLt).ne']
      · simp [E,Ne.symm E]
end SWComb
