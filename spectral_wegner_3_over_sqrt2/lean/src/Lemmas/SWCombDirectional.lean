import Lemmas.SWCombGraph
namespace SWComb
def cw {N : ℕ} (i j : Fin N) := if i.val ≤ j.val then j.val-i.val else N-i.val+j.val
private theorem atNext {N : ℕ} (i j : Fin N) : cw (nextSite i) j = (if i=j then N-1 else cw i j-1) := by
  have hi := i.isLt; have hj := j.isLt; simp only [cw,nextSite,Fin.ext_iff]; split_ifs <;> omega

theorem directional {N P g : ℕ} (f : Fin P ↪ Fin N) (hp : 0 < P) (hN : g ≤ N) (gap : ∀ i j, i ≠ j → g ≤ swCirc N (f i).val (f j).val) : ∃ d : Fin N → ℕ, (∀ i, d i = 0 ↔ ∃ j, f j=i) ∧ (∀ i, d i ≠ 0 → d (nextSite i) = d i-1) ∧ (∀ i, d i=0 → g-1 ≤ d (nextSite i)) := by
  classical
  have ne : (Finset.univ : Finset (Fin P)).Nonempty := ⟨⟨0,hp⟩,by simp⟩
  let d (i : Fin N) := Finset.univ.inf' ne (fun j => cw i (f j))
  have rep (i : Fin N) : ∃ j, d i=cw i (f j) := by obtain ⟨j,_,hj⟩ := Finset.exists_mem_eq_inf' ne (fun j => cw i (f j)); exact ⟨j,hj⟩
  have low (i : Fin N) (j : Fin P) : d i ≤ cw i (f j) := Finset.inf'_le _ (by simp)
  have zer (i : Fin N) : d i=0 ↔ ∃ j, f j=i := by
    constructor
    · intro h; obtain ⟨j,hj⟩ := rep i; refine ⟨j,Fin.ext ?_⟩; have ha := i.isLt; have hb := (f j).isLt; unfold cw at hj; split at hj <;> omega
    · rintro ⟨j,rfl⟩; have H := low (f j) j; simp [cw] at H; omega
  refine ⟨d,zer,?_,?_⟩
  · intro i hz
    have hyp (j : Fin P) : i ≠ f j := fun e => hz ((zer i).2 ⟨j,e.symm⟩)
    obtain ⟨t,ht⟩ := rep i; obtain ⟨s,hs⟩ := rep (nextSite i)
    have H := low (nextSite i) t; rw [atNext,ite_eq_right (hyp t)] at H
    have V := low i s; rw [atNext,ite_eq_right (hyp s)] at hs
    omega
  · intro i h; obtain ⟨j,rfl⟩ := (zer i).1 h
    obtain ⟨s,hs⟩ := rep (nextSite (f j)); rw [atNext] at hs
    by_cases e : j=s
    · subst s; simp at hs; omega
    · have hne := f.injective.ne e
      rw [ite_eq_right hne] at hs; have HH := gap j s e
      have H1 := (f j).isLt; have H2 := (f s).isLt
      unfold swCirc at HH; unfold cw at hs; split at hs <;> omega
end SWComb
