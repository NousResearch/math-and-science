import Lemmas.OrdMaskEndpoint
import Lemmas.OrdMatchingLoss
open scoped Classical
noncomputable section
private theorem ordThreeOne {n : ℕ} (G : SimpleGraph (Fin n)) (T K : Finset (Fin n)) (hm : ∀ v ∈ T, (T.filter (G.Adj v)).card ≤ 1) (h : 2*K.card < icoOrdDS G T T) : ∃ v ∈ T\K, ∃ w ∈ T\K, G.Adj v w := by
  let E := T\K
  have hC : (T\E).card ≤ K.card := Finset.card_le_card (by intro v; simp [E])
  have cost := icoOrdDSCap (d:=1) G (T\E) T (fun v hv => hm v (Finset.mem_sdiff.mp hv).1)
  have hh := icoOrdDSDelete G T E Finset.sdiff_subset
  by_contra! no
  have zero : icoOrdDS G E E = 0 := by
    apply Finset.sum_eq_zero; intro v hv; rw [Finset.card_eq_zero,Finset.filter_eq_empty_iff]; exact fun w hw => no v hv w hw
  omega
private def part3 : Fin 12 → Fin 3 := ![0,0,1,2,1,2,1,2,0,1,0,2]
private theorem coreCert : ∀ i j : Fin 12, SpectralTuranIcosahedron.icosaAdj i j = true → (part3 i = part3 j → ((i=0 ∧ j=1) ∨ (i=1 ∧ j=0) ∨ (i=4 ∧ j=9) ∨ (i=9 ∧ j=4) ∨ (i=7 ∧ j=11) ∨ (i=11 ∧ j=7))) := by decide
private def seed3 : Finset (Fin 12) := {0,1,4,9,7,11}
private def idx3 : Fin 12 → Fin 2 := ![0,1,0,0,0,0,0,0,0,1,0,1]
private theorem icoOrdThreePad {n : ℕ} (G : SimpleGraph (Fin n)) (c : Fin n → Fin 3) (R : Finset (Fin n)) (D : ℝ) (hf : icoFree G) (hed : ∀ v ∉ R, icoEdDeg G c v ≤ D) (hbig : ∀ i,12*(⌊D⌋₊+1)<(icoPart c i\R).card) (p : Fin 3 → Fin 2 → Fin n) (hp : ∀ i j, p i j ∈ icoPart c i\R) (he : ∀ i, G.Adj (p i 0) (p i 1)) (hcross : ∀ i j, i ≠ j → ∀ u v, G.Adj (p i u) (p j v)) : False := by
  let f (i : Fin 12) := p (part3 i) (idx3 i)
  let P (i : Fin 12) := icoPart c (part3 i) \ R
  have cert : ∀ i ∈ seed3, ∀ j ∈ seed3, part3 i = part3 j → idx3 i = idx3 j → i=j := by decide
  have hinj : Set.InjOn f seed3 := by
    intro i hi j hj eq
    have H := hp (part3 i) (idx3 i); have J := hp (part3 j) (idx3 j)
    have hp' : part3 i = part3 j := by simp [icoPart] at H J; exact H.1.symm.trans ((congrArg c eq).trans J.1)
    apply cert i hi j hj hp'
    change p (part3 i) (idx3 i) = p (part3 j) (idx3 j) at eq
    rw [hp'] at eq
    have einj (k : Fin 3) : Function.Injective (p k) := by intro x y heq; fin_cases x <;> fin_cases y <;> first | rfl | exact ((he k).ne heq).elim | exact ((he k).ne heq.symm).elim
    exact einj _ eq
  have hedge (i : Fin 12) (_ : i ∈ seed3) (j : Fin 12) (_ : j ∈ seed3) (hij : SpectralTuranIcosahedron.icosahedronGraph.Adj i j) : G.Adj (f i) (f j) := by
    by_cases h : part3 i = part3 j
    · rcases coreCert i j hij.2 h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> first | exact he _ | exact (he _).symm
    · exact hcross _ _ h _ _
  have miss (i : Fin 12) (hi : i ∉ seed3) (j : Fin 12) (hji : SpectralTuranIcosahedron.icosahedronGraph.Adj j i) (v : Fin n) (hv : v ∈ P j) : ((P i).filter (fun w => ¬G.Adj v w)).card ≤ ⌊D⌋₊ := by
    have H : part3 i ≠ part3 j := by intro h; rcases coreCert i j hji.symm.2 h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> exact hi (by decide)
    have hv' : c v = part3 j ∧ v ∉ R := by simpa [P,icoPart] using hv
    apply Nat.le_floor; apply (icoCrossMissEdDeg G c v (P i) ?_).trans (hed _ hv'.2)
    intro w hw; have hw' : c w=part3 i ∧ w ∉ R := by simpa [P,icoPart] using hw
    rwa [hw'.1,hv'.1]
  obtain ⟨F,_,_,hF⟩ := icoExtendPartial G seed3 f (fun i z => z ∈ P i) P (fun i _ => hp _ _) hinj hedge (fun _ _ _ h => h) (fun i _ => hbig _) miss
  exact hf ⟨F,F.injective,hF⟩

theorem icoOrdThreeMatch {n : ℕ} (G : SimpleGraph (Fin n)) (c : Fin n → Fin 3) (R : Finset (Fin n)) (D : ℝ) (hf : icoFree G) (hed : ∀ v ∉ R, icoEdDeg G c v ≤ D) (hbig : ∀ i,12*(⌊D⌋₊+1)<(icoPart c i\R).card) (T : Fin 3 → Finset (Fin n)) (hT : ∀ i, T i ⊆ icoPart c i\R) (hm : ∀ i, ∀ z ∈ T i, ((T i).filter (G.Adj z)).card ≤ 1) : ∃ i, icoOrdDS G (T i) (T i) ≤ 8*⌊D⌋₊ := by
  by_contra! hh
  let P (i : Fin 3) := icoPart c i\R
  have sel (i : Fin 3) (K : Finset (Fin n)) (hc : K.card ≤ 4*⌊D⌋₊) : ∃ p : Fin 2 → Fin n, (∀ j, p j ∈ T i\K) ∧ G.Adj (p 0) (p 1) := by
    obtain ⟨a,ha,b,hb,he⟩ := ordThreeOne G _ K (hm i) (by have := hh i; omega)
    exact ⟨![a,b],by intro j; fin_cases j <;> assumption,he⟩
  let K (i : Fin 3) (Q : Finset (Fin n)) := Q.biUnion (fun x => (T i).filter (fun y => ¬G.Adj x y))
  have cap (i : Fin 3) (Q : Finset (Fin n)) (hq : ∀ x ∈ Q, x ∉ R ∧ c x ≠ i) : (K i Q).card ≤ Q.card*⌊D⌋₊ := by
    apply Finset.card_biUnion_le_card_mul; intro x hx
    apply Nat.le_floor; apply (icoCrossMissEdDeg G c x (T i) ?_).trans (hed x (hq _ hx).1)
    intro w hw; have hw' : c w = i ∧ w ∉ R := by simpa [icoPart] using hT _ hw
    rw [hw'.1]; exact (hq _ hx).2.symm
  have avoid {i : Fin 3} {Q : Finset (Fin n)} {w x : Fin n} (hw : w ∈ T i\K i Q) (hx : x ∈ Q) : G.Adj x w := by
    by_contra hn; exact (Finset.mem_sdiff.mp hw).2 (Finset.mem_biUnion.mpr ⟨x,hx,Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hw).1,hn⟩⟩)
  have col {i : Fin 3} {v : Fin n} (h : v ∈ T i) : c v = i ∧ v ∉ R := by simpa [icoPart] using hT _ h
  obtain ⟨p,hp,ep⟩ := sel 0 ∅ (by simp)
  have pp (j) : p j ∈ T 0 := (Finset.mem_sdiff.mp (hp j)).1
  let U := Finset.univ.image p
  have uc : U.card ≤ 2 := by simpa [U] using Finset.card_image_le (s:=(Finset.univ : Finset (Fin 2))) (f:=p)
  have ucol (x) (hx : x ∈ U) : c x = 0 ∧ x ∉ R := by obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hx; exact col (pp j)
  have su (j) : p j ∈ U := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have c1 := cap 1 U (by intro x hx; have H := ucol x hx; exact ⟨H.2,by rw [H.1]; decide⟩)
  obtain ⟨q,hq,eq⟩ := sel 1 (K 1 U) (c1.trans (Nat.mul_le_mul_right _ (by omega)))
  have pq (j k) : G.Adj (p j) (q k) := avoid (hq k) (su j)
  have qq (j) : q j ∈ T 1 := (Finset.mem_sdiff.mp (hq j)).1
  let V := Finset.univ.image q
  have vc : V.card ≤ 2 := by simpa [V] using Finset.card_image_le (s:=(Finset.univ : Finset (Fin 2))) (f:=q)
  have vcol (x) (hx : x ∈ V) : c x = 1 ∧ x ∉ R := by obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hx; exact col (qq j)
  have sv (j) : q j ∈ V := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have c2 := cap 2 (U ∪ V) (by intro x hx; rcases Finset.mem_union.mp hx with hx|hx; have H := ucol x hx; exact ⟨H.2,by rw [H.1]; decide⟩; have H := vcol x hx; exact ⟨H.2,by rw [H.1]; decide⟩)
  obtain ⟨r,hr,er⟩ := sel 2 (K 2 (U ∪ V)) (c2.trans (Nat.mul_le_mul_right _ ((Finset.card_union_le ..).trans (by omega))))
  have pr (j k) : G.Adj (p j) (r k) := avoid (hr k) (Finset.mem_union_left _ (su j))
  have qr (j k) : G.Adj (q j) (r k) := avoid (hr k) (Finset.mem_union_right _ (sv j))
  have rr (j) : r j ∈ T 2 := (Finset.mem_sdiff.mp (hr j)).1
  apply icoOrdThreePad G c R D hf hed hbig ![p,q,r]
  · intro i j; fin_cases i <;> apply hT <;> first | exact pp j | exact qq j | exact rr j
  · intro i; fin_cases i <;> assumption
  · intro i j hn u v; fin_cases i <;> fin_cases j <;> first | contradiction | exact pq _ _ | exact pr _ _ | exact qr _ _ | exact (pq _ _).symm | exact (pr _ _).symm | exact (qr _ _).symm
