import Lemmas.SingleBudget
open scoped Classical
noncomputable section
private theorem ordNoSix {n : ℕ} (G : SimpleGraph (Fin n)) (T : Finset (Fin n)) (np : ¬∃ f : Fin 6 ↪ Fin n, (∀ i, f i ∈ T) ∧ ∀ j : Fin 5, G.Adj (f j.castSucc) (f j.succ)) (a b c d e g : Fin n) (hn : [a,b,c,d,e,g].Nodup) (hT : ∀ z ∈ [a,b,c,d,e,g], z ∈ T) (ab : G.Adj a b) (bc : G.Adj b c) (cd : G.Adj c d) (de : G.Adj d e) (eg : G.Adj e g) : False := by
  let p : Fin 6 ↪ Fin n := ⟨[a,b,c,d,e,g].get,(List.nodup_iff_injective_get.mp hn)⟩
  exact np ⟨p,fun i => hT _ (List.get_mem ..),by intro j; fin_cases j <;> first | exact ab | exact bc | exact cd | exact de | exact eg⟩
theorem icoOrdMaskEndpoint {n : ℕ} (G : SimpleGraph (Fin n)) (c : Fin n → Fin 3) (R U : Finset (Fin n)) (hu : U ⊆ R) (D : ℝ) (hf : icoFree G) (hed : ∀ v ∉ R, icoEdDeg G c v ≤ D) (a b e : Fin 3) (hab : b ≠ a) (hae : e ≠ a) (hbe : e ≠ b) (x : Fin 3 → Fin n) (hx : ∀ i, x i ∈ icoPart c i \ R) (hsize : ∀ i, 12*(⌊D⌋₊+1) < (icoMaskFiber G U (icoPart c i \ R) (x i)).card) : let S := U.filter (fun v => ∀ i, G.Adj v (x i)); S.card ≤ 2 ∧ (1 < S.card → ∀ w ∈ icoPart c a \ R, ¬ G.Adj (x a) w) := by
  intro S
  let P (i : Fin 3) := icoPart c i \ R
  let F (i : Fin 3) := icoMaskFiber G U (P i) (x i)
  have sub (i : Fin 3) : F i ⊆ P i := Finset.filter_subset _ _
  have sr : S ⊆ R := fun _ h => hu (Finset.mem_filter.mp h).1
  have cross {u v} (h : u ∈ S) (hv : v ∈ P a) : u ≠ v := by rintro rfl; exact (Finset.mem_sdiff.mp hv).2 (sr h)
  have cover {u v} (hu' : u ∈ S) {i : Fin 3} (hv : v ∈ F i) : G.Adj u v := by
    have H := Finset.mem_filter.mp hu'
    have hm : u ∈ icoMask G U (x i) := Finset.mem_filter.mpr ⟨H.1,H.2 i⟩
    have hm' : u ∈ icoMask G U v := (Finset.mem_filter.mp hv).2.symm ▸ hm
    exact (Finset.mem_filter.mp hm').2
  have big (i : Fin 3) : 12*(⌊D⌋₊+1) < (F i).card := hsize i
  have np := icoMaskAuxNoPath G c R S (F b) (F e) a b e hab hae hbe D hf hed (sub _) (sub _) (fun _ hs _ hv => cover hs hv) (fun _ hs _ hv => cover hs hv) (by have := big b; omega) (by have := big e; omega)
  have mS {r} (h : r ∈ S) : r ∈ P a ∪ S := Finset.mem_union_right _ h
  have mA {r} (h : r ∈ P a) : r ∈ P a ∪ S := Finset.mem_union_left _ h
  constructor
  · by_contra! hsize'
    obtain ⟨p,hp,q,hq,r,hr,hpq,hpr,hqr⟩ := Finset.two_lt_card.mp hsize'
    obtain ⟨u,hu',v,hv,w,hw,huv,huw,hvw⟩ := Finset.two_lt_card.mp (show 2 < (F a).card by have := big a; omega)
    have mems := fun z (hz : z ∈ [p,u,q,v,r,w]) => (show z ∈ P a ∪ S by simp at hz; rcases hz with rfl|rfl|rfl|rfl|rfl|rfl <;> first | apply mS; assumption | apply mA; apply sub a; assumption)
    apply ordNoSix G (P a ∪ S) np p u q v r w _ mems (cover hp hu') (cover hq hu').symm (cover hq hv) (cover hr hv).symm (cover hr hw)
    simp [List.nodup_cons]; grind only [cross hp (sub a hu'),cross hp (sub a hv),cross hp (sub a hw),cross hq (sub a hu'),cross hq (sub a hv),cross hq (sub a hw),cross hr (sub a hu'),cross hr (sub a hv),cross hr (sub a hw)]
  · intro hs w hw hxw
    obtain ⟨p,hp,q,hq,hpq⟩ := Finset.one_lt_card.mp hs
    let Z := F a \ {w,x a}
    have hZ : 1 < Z.card := by
      have H := Finset.card_le_card_sdiff_add_card (s:=F a) (t:={w,x a})
      have ht := Finset.card_insert_le w ({x a} : Finset (Fin n)); simp only [Finset.card_singleton] at ht
      dsimp only [Z]; have HH := big a; omega
    obtain ⟨u,hu',v,hv,huv⟩ := Finset.one_lt_card.mp hZ
    obtain ⟨huf,hun⟩ := Finset.mem_sdiff.mp hu'; obtain ⟨hvf,hvn⟩ := Finset.mem_sdiff.mp hv
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hun hvn
    have xa := hx a
    have mems := fun z (hz : z ∈ [w,x a,p,u,q,v]) => (show z ∈ P a ∪ S by simp at hz; rcases hz with rfl|rfl|rfl|rfl|rfl|rfl <;> first | apply mS; assumption | apply mA; assumption | apply mA; apply sub a; assumption)
    apply ordNoSix G (P a ∪ S) np w (x a) p u q v _ mems hxw.symm ((Finset.mem_filter.mp hp).2 a).symm (cover hp huf) (cover hq huf).symm (cover hq hvf)
    simp [List.nodup_cons]; grind only [hxw.ne,cross hp hw,cross hp xa,cross hp (sub a huf),cross hp (sub a hvf),cross hq hw,cross hq xa,cross hq (sub a huf),cross hq (sub a hvf)]
