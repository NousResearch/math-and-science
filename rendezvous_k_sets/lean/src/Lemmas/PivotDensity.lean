import Lemmas.PartOne
namespace RendezvousKSets
variable {n : ℕ} {α : Type} [Fintype α]

theorem pivot_density (A : DFA n α) (h : IsSynchronizing A) (hn : 0 < n) (d : ℕ) (hd : d < n) : ∃ q : Fin n, ∃ N : Finset (Fin n), q ∉ N ∧ d ≤ N.card ∧ ∀ z ∈ N, ∃ v : List α, v.length ≤ (n*d+1)/2 ∧ applyWord A v z = applyWord A v q := by
  classical
  let t := (n*d+1)/2
  let short (a b : Fin n) := ∃ v : List α, v.length ≤ t ∧ applyWord A v a = applyWord A v b
  let N (a : Fin n) := Finset.univ.filter (fun b => b ≠ a ∧ short b a)
  have mem (a b : Fin n) : b ∈ N a ↔ b ≠ a ∧ short b a := by simp [N]
  by_cases all : ∀ a b, short a b
  · let q : Fin n := ⟨0,hn⟩
    refine ⟨q,Finset.univ.erase q,Finset.notMem_erase _ _,?_,fun z _ => all z q⟩
    simp [Finset.card_erase_of_mem, show d ≤ n-1 by omega]
  push Not at all
  obtain ⟨a,b,hab⟩ := all
  obtain ⟨reset,p,hr⟩ := h
  have existLen (x y : Fin n) : ∃ l : ℕ, ∃ w : List α, w.length = l ∧ applyWord A w x = applyWord A w y := ⟨_,reset,rfl,(hr x).trans (hr y).symm⟩
  let dist (x y : Fin n) := Nat.find (existLen x y)
  have achieved (x y : Fin n) : ∃ w : List α, w.length = dist x y ∧ applyWord A w x = applyWord A w y := Nat.find_spec (existLen x y)
  have lower (x y : Fin n) (w : List α) (hw : applyWord A w x = applyWord A w y) : dist x y ≤ w.length := Nat.find_min' (existLen x y) ⟨w,rfl,hw⟩
  have flip (x y : Fin n) : dist x y = dist y x := by
    apply le_antisymm <;> (first | obtain ⟨w,hw,hm⟩ := achieved y x; exact hw ▸ lower _ _ w hm.symm | obtain ⟨w,hw,hm⟩ := achieved x y; exact hw ▸ lower _ _ w hm.symm)
  obtain ⟨w,hw,hm⟩ := achieved a b
  have long : t < w.length := lt_of_not_ge (fun e => hab ⟨w,e,hm⟩)
  let j (i : Fin t) := w.length - (i.val+1)
  let X (i : Fin t) := applyWord A (w.take (j i)) a
  let Y (i : Fin t) := applyWord A (w.take (j i)) b
  have measure (i : Fin t) : dist (X i) (Y i) = i.val+1 := by
    have hi := i.isLt
    have hj : j i ≤ w.length := Nat.sub_le _ _
    have remn : (w.drop (j i)).length = i.val+1 := by simp only [List.length_drop,j]; omega
    have mt : applyWord A (w.drop (j i)) (X i) = applyWord A (w.drop (j i)) (Y i) := by simpa only [X,Y,←applyWord_append,List.take_append_drop] using hm
    refine le_antisymm (remn ▸ lower _ _ _ mt) ?_
    obtain ⟨v,hv,he⟩ := achieved (X i) (Y i)
    have q := lower a b (w.take (j i) ++ v) (by simpa only [applyWord_append] using he)
    rw [←hw,List.length_append,List.length_take,min_eq_left hj,hv] at q
    dsimp [j] at q; omega
  let fst (i : Fin t × Bool) := if i.2 then X i.1 else Y i.1
  let snd (i : Fin t × Bool) := if i.2 then Y i.1 else X i.1
  have distance (i : Fin t × Bool) : dist (fst i) (snd i) = i.1.val+1 := by
    rcases i with ⟨i,b⟩; cases b <;> simp only [fst,snd,ite_true,ite_false,Bool.false_eq_true] <;> first | exact measure i | exact (flip _ _).trans (measure i)
  have neq (i : Fin t × Bool) : snd i ≠ fst i := by
    intro eq
    have hh := lower (fst i) (snd i) [] (by simpa [applyWord] using eq.symm)
    rw [distance] at hh; simp at hh
  let F (i : Fin t × Bool) : Σ q : Fin n, ↥(N q) := ⟨fst i,snd i,(mem _ _).2 ⟨neq i,by
    obtain ⟨v,hv,he⟩ := achieved (fst i) (snd i)
    exact ⟨v,by rw [hv,distance]; exact i.1.isLt,he.symm⟩⟩⟩
  have inj : Function.Injective F := by
    rintro ⟨i,b₁⟩ ⟨j,b₂⟩ eq
    have ef : fst (i,b₁) = fst (j,b₂) := congrArg Sigma.fst eq
    have es : snd (i,b₁) = snd (j,b₂) := congrArg (fun u : Σ q : Fin n, ↥(N q) => u.2.val) eq
    have v := distance (i,b₁); rw [ef,es,distance] at v
    obtain rfl : i = j := Fin.ext (by simpa using v.symm)
    cases b₁ <;> cases b₂ <;> try rfl
    · exact (neq (i,true) ef).elim
    · exact (neq (i,false) ef).elim
  have count := Fintype.card_le_of_injective F inj
  simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,Fintype.card_sigma,Fintype.card_coe] at count
  have degree : ∃ q, d ≤ (N q).card := by
    by_contra! hlow
    have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0,hn⟩,Finset.mem_univ _⟩
    have too := Finset.sum_lt_sum_of_nonempty hne (fun i _ => hlow i)
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at too
    dsimp [t] at count; omega
  obtain ⟨q,hq⟩ := degree
  exact ⟨q,N q,fun h => ((mem _ _).1 h).1 rfl,hq,fun z hz => ((mem _ _).1 hz).2⟩
end RendezvousKSets
