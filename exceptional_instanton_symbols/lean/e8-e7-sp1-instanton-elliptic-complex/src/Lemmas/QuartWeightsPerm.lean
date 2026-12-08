import Lemmas.QuartSymSum
namespace E8E7Sp1InstantonComplex.QuartWeights
open QuartSym
set_option maxHeartbeats 1500000
abbrev D := Fin 25
def prof (v : List D) : Profile := fun j => v[j.val]?.getD 0
abbrev key (v : List D) := encodeW (prof v)
private lemma atSwap (p s : List D) (a b : D) (j : ℕ) :
  (p ++ b :: a :: s)[j]? = (p ++ a :: b :: s)[axSwap p.length j]? := by
  by_cases h : j < p.length
  · have e : axSwap p.length j = j := by simp [axSwap, Nat.ne_of_lt h,show j ≠ p.length + 1 by omega]
    rw [e,List.getElem?_append_left h,List.getElem?_append_left h]
  · rcases Nat.eq_or_lt_of_le (Nat.le_of_not_gt h) with e|e
    · subst j; simp [axSwap]
    · rcases Nat.eq_or_lt_of_le e with z|z
      · subst j; simp [axSwap]
      · have hh : axSwap p.length j = j := by simp [axSwap,show j ≠ p.length by omega,show j ≠ p.length+1 by omega]
        rw [hh,List.getElem?_append_right (by omega),List.getElem?_append_right (by omega)]
        obtain ⟨k,hk⟩ : ∃ k, j-p.length = k+1+1 := ⟨j-p.length-2,by omega⟩
        simp [hk]
private theorem stepFix : ∀ q : Fin 9, q.val < 7 → q.val ≠ 1 → axMove q 0 = 0 := by decide +kernel
private lemma swap_rank (d : Bool) (p s : List D) (a b : D) (h : p.length < 7) (hd : d = false ∨ p.length ≠ 1) :
 blockRank d (key (p ++ b :: a :: s)) = blockRank d (key (p ++ a :: b :: s)) := by
  let q : Fin 9 := ⟨p.length,by omega⟩
  have hs : ∀ j : Fin 9, axSwap p.length j.val < 9 := by intro j; have := j.isLt; unfold axSwap; split_ifs <;> omega
  have hw : prof (p ++ b :: a :: s) = moveW q (prof (p ++ a :: b :: s)) := by
    funext j
    have hn : negDigit q j = false := by simp [negDigit,q,show p.length ≠ 7 by omega,show p.length ≠ 8 by omega]
    simp only [moveW,hn,Bool.false_eq_true,ite_false,coord,q,h,ite_true,prof,Fin.val_ofNat,Nat.mod_eq_of_lt (hs j)]
    exact congrArg (fun o : Option D => o.getD 0) (atSwap p s a b j.val)
  have hg : d = false ∨ wordAxis [q] 0 = 0 := hd.imp_right (stepFix q h)
  have he := block_orbit d [q] (prof (p ++ a :: b :: s)) hg
  change blockRank d (encodeW (moveW q (prof (p ++ a :: b :: s)))) = _ at he
  exact (congrArg (fun v => blockRank d (encodeW v)) hw).trans he
theorem middle_rank (d : Bool) {v w : List D} (hp : v.Perm w) (p s : List D) (h : p.length + v.length ≤ 8) (hd : d = false ∨ p.length + v.length ≤ 2 ∨ 2 ≤ p.length) :
 blockRank d (key (p ++ v ++ s)) = blockRank d (key (p ++ w ++ s)) := by
  induction hp generalizing p with
  | nil => rfl
  | cons x hp ih =>
    simp only [List.length_cons] at h hd
    have h' := ih (p ++ [x]) (by simp only [List.length_append,List.length_singleton]; omega) (by simp only [List.length_append,List.length_singleton]; rcases hd with hh|hh|hh; exact .inl hh; exact .inr (.inl (by omega)); exact .inr (.inr (by omega)))
    simpa [List.append_assoc] using h'
  | swap x y v =>
    simp only [List.length_cons] at h hd
    simpa [List.append_assoc] using swap_rank d p (v ++ s) x y (by omega) (by rcases hd with hh|hh|hh; exact .inl hh; exact .inr (by omega); exact .inr (by omega))
  | trans hp hq ih ij => exact (ih p h hd).trans (ij p (by rwa [←hp.length_eq]) (by rwa [←hp.length_eq]))
theorem perm_rank (d : Bool) {a b c e : List D} (p : a.Perm b) (q : c.Perm e) (h : a.length = 2) (k : c.length = 6) (t : D) : blockRank d (key (a ++ c ++ [t])) = blockRank d (key (b ++ e ++ [t])) := by
  have hb : b.length = 2 := p.length_eq.symm.trans h
  have h₁ := middle_rank d p [] (c ++ [t]) (by simp [h]) (Or.inr (Or.inl (by simp [h])))
  have h₂ := middle_rank d q b [t] (by omega) (Or.inr (Or.inr (by omega)))
  simpa [List.append_assoc] using h₁.trans (by simpa [List.append_assoc] using h₂)
end E8E7Sp1InstantonComplex.QuartWeights
