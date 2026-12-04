import Lemmas.AutomataCore
namespace RendezvousKSets
variable {n : ℕ} {α : Type} [Fintype α] (A : DFA n α)

theorem rdv_pivot_growth (w : List α) (P T N : Finset (Fin n)) (p q : Fin n) (t B : ℕ)
    (hPT : Disjoint P T) (hP : ∀ x ∈ P, applyWord A w x = p)
    (hT : ∀ x ∈ T, applyWord A w x = q)
    (hN : q ∉ N) (hshort : ∀ z ∈ N, ∃ v : List α, v.length ≤ t ∧ applyWord A v z = applyWord A v q)
    (hpair : ∀ i j : Fin n, ∃ v : List α, v.length ≤ B ∧ applyWord A v i = applyWord A v j)
    (hsize : n + 1 < N.card + (Finset.univ.image (applyWord A w)).card) :
    HasRendezvous A (P.card + T.card + 1) (w.length + t + B) := by
  classical
  let I := Finset.univ.image (applyWord A w)
  have he : ∃ z ∈ N ∩ I, z ≠ p := by
    by_contra! h
    have hsub : N ∩ I ⊆ {p} := fun a ha => Finset.mem_singleton.mpr (h a ha)
    have hsmall := Finset.card_le_card hsub
    have htot := Finset.card_union_add_card_inter N I
    have hcap : (N ∪ I).card ≤ n := by simpa using (Finset.card_le_univ (N ∪ I))
    change n + 1 < N.card + I.card at hsize
    simp only [Finset.card_singleton] at hsmall
    omega
  obtain ⟨z, hz, hzp⟩ := he
  obtain ⟨hzN,hzI⟩ := Finset.mem_inter.mp hz
  have hzq : z ≠ q := fun h => hN (h ▸ hzN)
  obtain ⟨x, _, hx⟩ := Finset.mem_image.mp hzI
  have hxout : x ∉ P ∪ T := by
    intro hx'
    rcases Finset.mem_union.mp hx' with hp|ht
    · exact hzp (hx.symm.trans (hP x hp))
    · exact hzq (hx.symm.trans (hT x ht))
  obtain ⟨v,hv,hm⟩ := hshort z hzN
  obtain ⟨b,hb,hb'⟩ := hpair (applyWord A v p) (applyWord A v q)
  refine ⟨(w ++ v) ++ b, applyWord A b (applyWord A v q), ?_, ?_⟩
  · simp only [List.length_append]; omega
  · have hsub : insert x (P ∪ T) ⊆ Finset.univ.filter (fun y => applyWord A ((w ++ v) ++ b) y = applyWord A b (applyWord A v q)) := by
      intro y hy
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      simp only [applyWord_append]
      rcases Finset.mem_insert.mp hy with rfl|hy
      · rw [hx, hm]
      · rcases Finset.mem_union.mp hy with h|h
        · rwa [hP y h]
        · rw [hT y h]
    simpa [Finset.card_insert_of_notMem hxout, Finset.card_union_of_disjoint hPT] using Finset.card_le_card hsub

def grFiber (f : Fin n → Fin n) (q : Fin n) : Finset (Fin n) := Finset.univ.filter fun x => f x = q

def grDouble (f : Fin n → Fin n) (p : Fin n) : Finset (Fin n) := ((Finset.univ.image f).erase p).filter fun q => 2 ≤ (grFiber f q).card

private theorem gr_mem {f : Fin n → Fin n} {q x : Fin n} : x ∈ grFiber f q ↔ f x = q := by simp [grFiber]

private theorem gr_disj (f : Fin n → Fin n) {p q : Fin n} (hpq : p ≠ q) : Disjoint (grFiber f p) (grFiber f q) :=
  Finset.disjoint_left.mpr fun _ hp hq => hpq ((gr_mem.mp hp).symm.trans (gr_mem.mp hq))

private theorem gr_packet_merge (w : List α) (P T : Finset (Fin n)) (p q : Fin n) (B : ℕ)
    (hPT : Disjoint P T) (hP : ∀ x ∈ P, applyWord A w x = p)
    (hT : ∀ x ∈ T, applyWord A w x = q)
    (hpair : ∀ i j : Fin n, ∃ v : List α, v.length ≤ B ∧ applyWord A v i = applyWord A v j) :
    HasRendezvous A (P.card + T.card) (w.length + B) := by
  obtain ⟨v,hv,hm⟩ := hpair p q
  refine ⟨w ++ v, applyWord A v q, by simp; omega, ?_⟩
  have hsub : P ∪ T ⊆ grFiber (applyWord A (w ++ v)) (applyWord A v q) := by
    intro x hx
    apply gr_mem.mpr
    rw [applyWord_append]
    rcases Finset.mem_union.mp hx with hp|ht
    · rwa [hP x hp]
    · rw [hT x ht]
  rw [← Finset.card_union_of_disjoint hPT]
  exact Finset.card_le_card hsub

private theorem gr_mono {u v B : ℕ} (h : u ≤ v) (hr : HasRendezvous A v B) : HasRendezvous A u B := by
  obtain ⟨w,q,hl,hw⟩ := hr
  exact ⟨w,q,hl,h.trans hw⟩

theorem rdv_lowrank_four (w : List α) (p : Fin n) (s d B : ℕ)
    (hp : p ∈ Finset.univ.image (applyWord A w)) (hs : s ≤ (grFiber (applyWord A w) p).card)
    (hr : (Finset.univ.image (applyWord A w)).card + d ≤ n + 1)
    (hd : s + 3 < d)
    (hpair : ∀ i j : Fin n, ∃ v : List α, v.length ≤ B ∧ applyWord A v i = applyWord A v j)
    (hcomp : ∀ S : Finset (Fin n), 2 ≤ S.card → ∃ v : List α, v.length ≤ (n-S.card+2).choose 2 ∧
       ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ applyWord A v a = applyWord A v b) :
    HasRendezvous A (s+3) (w.length+B) ∨ HasRendezvous A (s+4) (w.length+(n-(d-s-2)+2).choose 2+B) := by
  classical
  let f := applyWord A w
  let I := Finset.univ.image f
  let F := grFiber f
  let D := grDouble f p
  change s ≤ (F p).card at hs
  by_cases hbig : s+3 ≤ (F p).card
  · exact Or.inl ⟨w,p,by omega,hbig⟩
  by_cases hthree : ∃ q ∈ I.erase p, 3 ≤ (F q).card
  · obtain ⟨q,hq,hq3⟩ := hthree
    exact Or.inl (gr_mono A (by omega : s+3 ≤ (F p).card+(F q).card)
      (gr_packet_merge A w (F p) (F q) p q B (gr_disj f (Finset.mem_erase.mp hq).1.symm) (fun _ hx => gr_mem.mp hx) (fun _ hx => gr_mem.mp hx) hpair))
  have hcount : n+1 = I.card+(F p).card+D.card := by
    have hsum : ∑ q ∈ I, (F q).card = n := by
      simpa [F, grFiber] using (Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin n))) (t := I) (f := f) (fun a ha => Finset.mem_image_of_mem f ha)).symm
    have hsum' := Finset.sum_erase_add I (fun q => (F q).card) hp
    have hsmall : ∑ q ∈ I.erase p, (F q).card = (I.erase p).card+D.card := by
      calc
        _ = ∑ q ∈ I.erase p, (1 + if 2 ≤ (F q).card then 1 else 0) := by
          apply Finset.sum_congr rfl
          intro q hq
          have hlt : ¬ 3 ≤ (F q).card := fun h => hthree ⟨q,hq,h⟩
          obtain ⟨x, _, hx⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hq).2
          have hpos : 0 < (F q).card := Finset.card_pos.mpr ⟨x,gr_mem.mpr hx⟩
          split <;> omega
        _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_boole]; simp [D, grDouble, I, F]
    have he := Finset.card_erase_add_one (s := I) hp
    omega
  change I.card + d ≤ n + 1 at hr
  have hD : d-s-2 ≤ D.card := by omega
  obtain ⟨v,hv,a,ha,b,hb,hab,hm⟩ := hcomp D (by omega)
  have ha' := Finset.mem_filter.mp (show a ∈ grDouble f p from ha)
  have hb' := Finset.mem_filter.mp (show b ∈ grDouble f p from hb)
  have hPa := gr_disj f (Finset.mem_erase.mp ha'.1).1.symm
  have hPb := gr_disj f (Finset.mem_erase.mp hb'.1).1.symm
  have hPT : Disjoint (F p) (F a ∪ F b) := Finset.disjoint_union_right.mpr ⟨hPa,hPb⟩
  have h := gr_packet_merge A (w++v) (F p) (F a ∪ F b) (applyWord A v p) (applyWord A v b) B hPT
    (fun x hx => by rw [applyWord_append, show applyWord A w x = p from gr_mem.mp hx])
    (fun x hx => by
      rw [applyWord_append]
      rcases Finset.mem_union.mp hx with h|h
      · rwa [show applyWord A w x = a from gr_mem.mp h]
      · rw [show applyWord A w x = b from gr_mem.mp h]) hpair
  have hsize : s + 4 ≤ (F p).card + (F a ∪ F b).card := by
    rw [Finset.card_union_of_disjoint (gr_disj f hab)]
    have hA : 2 ≤ (F a).card := ha'.2
    have hB : 2 ≤ (F b).card := hb'.2
    omega
  obtain ⟨u,q,hl,hu⟩ := gr_mono A hsize h
  have hcost : (n - D.card + 2).choose 2 ≤ (n-(d-s-2)+2).choose 2 := Nat.choose_le_choose 2 (by omega)
  simp only [List.length_append] at hl
  exact Or.inr ⟨u,q,by omega,hu⟩

theorem rdv_prepare_pivot (w : List α) (p q : Fin n) (s H : ℕ) (hs : s ≤ (grFiber (applyWord A w) p).card) (hn : s+2 ≤ n)
    (hroute : ∀ i j : Fin n, ∃ v : List α, v.length ≤ H ∧ applyWord A v i = j)
    (hcomp : ∀ S : Finset (Fin n), 2 ≤ S.card → ∃ v : List α, v.length ≤ (n-S.card+2).choose 2 ∧
       ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ applyWord A v a = applyWord A v b) :
    ∃ (u : List α) (P T : Finset (Fin n)) (p' : Fin n), u.length ≤ w.length+(s+2).choose 2+H ∧
      P.card = s ∧ T.card = 2 ∧ Disjoint P T ∧ (∀ x ∈ P, applyWord A u x = p') ∧ (∀ x ∈ T, applyWord A u x = q) := by
  classical
  obtain ⟨P,hP,hPc⟩ := Finset.exists_subset_card_eq hs
  let f := applyWord A w
  let U := Pᶜ
  have hU : U.card = n-s := by simp [U,Finset.card_compl,hPc]
  have he : ∃ (v : List α) (a b : Fin n), v.length ≤ (s+2).choose 2 ∧ a ∈ U ∧ b ∈ U ∧ a ≠ b ∧ applyWord A v (f a) = applyWord A v (f b) := by
    by_cases h : Set.InjOn f (↑U : Set (Fin n))
    · have hI : (U.image f).card = n-s := (Finset.card_image_of_injOn h).trans hU
      obtain ⟨v,hv,i,hi,j,hj,hij,hm⟩ := hcomp (U.image f) (by omega)
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hj
      have hN : n-(U.image f).card=s := by omega
      rw [hN] at hv
      exact ⟨v,a,b,hv,ha,hb,fun h => hij (congrArg f h),hm⟩
    · unfold Set.InjOn at h
      push Not at h
      obtain ⟨a,ha,b,hb,hf,hab⟩ := h
      exact ⟨[],a,b,by simp,ha,hb,hab,hf⟩
  obtain ⟨v,a,b,hv,ha,hb,hab,hm⟩ := he
  obtain ⟨r,hr,hr'⟩ := hroute (applyWord A v (f b)) q
  refine ⟨(w++v)++r,P,{a,b},applyWord A r (applyWord A v p),?_,hPc,Finset.card_pair hab,?_,?_,?_⟩
  · simp only [List.length_append]; omega
  · apply Finset.disjoint_left.mpr
    intro x hx hx'
    have ha' : a ∉ P := Finset.mem_compl.mp ha
    have hb' : b ∉ P := Finset.mem_compl.mp hb
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx'
    rcases hx' with rfl|rfl <;> contradiction
  · intro x hx
    have hfx : applyWord A w x = p := (Finset.mem_filter.mp (hP hx)).2
    simp only [applyWord_append,hfx]
  · intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rw [applyWord_append,applyWord_append]
    change applyWord A r (applyWord A v (f x)) = q
    rcases hx with rfl|rfl
    · rwa [hm]
    · exact hr'

theorem rdv_growth_branches (s L H B t : ℕ) (hs : 0 < s) (hn : s+2 ≤ n) (hL : HasRendezvous A s L)
    (q : Fin n) (N : Finset (Fin n)) (hq : q ∉ N)
    (hshort : ∀ z ∈ N, ∃ v : List α, v.length ≤ t ∧ applyWord A v z = applyWord A v q)
    (hroute : ∀ i j : Fin n, ∃ v : List α, v.length ≤ H ∧ applyWord A v i = j)
    (hpair : ∀ i j : Fin n, ∃ v : List α, v.length ≤ B ∧ applyWord A v i = applyWord A v j)
    (hcomp : ∀ S : Finset (Fin n), 2 ≤ S.card → ∃ v : List α, v.length ≤ (n-S.card+2).choose 2 ∧
       ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ applyWord A v a = applyWord A v b) :
    let C := L+(s+2).choose 2+H
    (N.card ≤ s+3 ∧ HasRendezvous A (s+2) (C+B)) ∨
    HasRendezvous A (s+3) (C+t+B) ∨ HasRendezvous A (s+4) (C+(n-(N.card-s-2)+2).choose 2+B) := by
  classical
  dsimp only
  obtain ⟨w,p,hw,hwp⟩ := hL
  obtain ⟨u,P,T,p',hu,hP,hT,hPT,hup,hut⟩ := rdv_prepare_pivot A w p q s H hwp hn hroute hcomp
  have hcost : u.length ≤ L+(s+2).choose 2+H := by omega
  have mono {k j J : ℕ} (h : j ≤ J) (hw : HasRendezvous A k j) : HasRendezvous A k J := by
    obtain ⟨v,x,hv,hx⟩ := hw; exact ⟨v,x,hv.trans h,hx⟩
  by_cases hd : N.card ≤ s+3
  · refine Or.inl ⟨hd, ?_⟩
    obtain ⟨v,hv,hm⟩ := hpair p' q
    refine ⟨u++v, applyWord A v q, ?_, ?_⟩
    · simp only [List.length_append]; omega
    · have sub : P ∪ T ⊆ grFiber (applyWord A (u++v)) (applyWord A v q) := by
        intro x hx
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _,?_⟩
        rw [applyWord_append]
        rcases Finset.mem_union.mp hx with hp|ht
        · rwa [hup x hp]
        · rw [hut x ht]
      have h := Finset.card_le_card sub
      simpa only [Finset.card_union_of_disjoint hPT,hP,hT,grFiber] using h
  by_cases hr : n + 1 < N.card + (Finset.univ.image (applyWord A u)).card
  · refine Or.inr (Or.inl (mono (by omega : u.length+t+B ≤ L+(s+2).choose 2+H+t+B) ?_))
    simpa [hP,hT,Nat.add_assoc] using rdv_pivot_growth A u P T N p' q t B hPT hup hut hq hshort hpair hr
  have hsub : P ⊆ grFiber (applyWord A u) p' := fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _,hup x hx⟩
  have hPos : 0 < P.card := by omega
  obtain ⟨x,hx⟩ := Finset.card_pos.mp hPos
  have hm : p' ∈ Finset.univ.image (applyWord A u) := Finset.mem_image.mpr ⟨x,Finset.mem_univ _,hup _ hx⟩
  rcases rdv_lowrank_four A u p' s N.card B hm (hP ▸ Finset.card_le_card hsub) (by omega) (by omega) hpair hcomp with ha|hb
  · exact Or.inr (Or.inl (mono (by omega) ha))
  · exact Or.inr (Or.inr (mono (by omega) hb))
end RendezvousKSets
