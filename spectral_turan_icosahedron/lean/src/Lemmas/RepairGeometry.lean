import Lemmas.RepairFinite
import Lemmas.ThreeCenterCap
import Lemmas.TransversalDelete
open scoped Classical
noncomputable section

private theorem icoRepCount {n : ℕ} (G : SimpleGraph (Fin n)) (T : Finset (Fin n)) (v : Fin n) : icoDeg G v + T.card + (((Finset.univ \ T).filter (fun w => ¬G.Adj v w)).card:ℝ) = n + ((T.filter (G.Adj v)).card:ℝ) := by
  let N := Finset.univ.filter (G.Adj v)
  let U := (Finset.univ : Finset (Fin n)) \ T
  have h : N.card = (T.filter (G.Adj v)).card+(U.filter (G.Adj v)).card := by
    have e : N = T.filter (G.Adj v) ∪ U.filter (G.Adj v) := by ext w; simp [N,U]; tauto
    rw [e,Finset.card_union_of_disjoint]
    exact Finset.disjoint_left.mpr fun w h1 h2 => (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).2 (Finset.mem_filter.mp h1).1
  have h' := Finset.card_filter_add_card_filter_not (s:=U) (G.Adj v)
  have t := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ T)
  change U.card + T.card = _ at t
  simp only [Finset.card_univ,Fintype.card_fin] at t
  change (N.card:ℝ) + T.card + ((U.filter (fun w => ¬G.Adj v w)).card:ℝ) = _
  exact_mod_cast (show N.card + T.card + (U.filter (fun w => ¬G.Adj v w)).card = n+(T.filter (G.Adj v)).card by omega)

theorem icoRepairGeometry {n : ℕ} (G : SimpleGraph (Fin n)) (hf : icoFree G) (c : Fin n → Fin 3) (D : ℝ) (hD : 1 ≤ D) (hn : 10000*D ≤ n) (hb : ∀ a, |((icoPart c a).card:ℝ)-n/3| ≤ D) (hedit : 4*(icoInt G c Finset.univ + icoHole G c) ≤ D^2) (hdeg : ∀ v, 2*(n:ℝ)/3-D ≤ icoDeg G v) (p q : Fin n) (hpq : p ≠ q) (hp : n-D ≤ icoDeg G p) (hq : n-D ≤ icoDeg G q) : ∃ (k : Fin n → Fin 3) (P : Fin 3 → Finset (Fin n)) (d : ℕ), (∀ a w, w ∈ P a → k w = a) ∧ (∀ a, 12*(d+1) < (P a).card) ∧ (∀ a z, (z = p ∨ z = q ∨ k z ≠ a) → ((P a).filter (fun w => ¬G.Adj z w)).card ≤ d) ∧ ∀ z, z ≠ p → z ≠ q → icoDeg G z ≤ 2*(n:ℝ)/3+15*D := by
  obtain ⟨R,hr,hed⟩ := icoTransversalDelete G c D (by linarith) hedit
  let T := icoPart c
  let P (a) := T a \ R
  let miss (z : Fin n) := Finset.univ.filter (fun w => ¬G.Adj z w)
  have total (z : Fin n) : (miss z).card + (Finset.univ.filter (G.Adj z)).card = n := by simpa [miss,add_comm] using Finset.card_filter_add_card_filter_not (s:=Finset.univ) (G.Adj z)
  have mroot {z : Fin n} (hz : z = p ∨ z = q) : ((miss z).card:ℝ) ≤ D := by
    have e : ((miss z).card:ℝ)+icoDeg G z = n := by unfold icoDeg; exact_mod_cast total z
    rcases hz with h | h <;> rw [h] at e ⊢ <;> linarith
  have low (z : Fin n) (hzp : z ≠ p) (hzq : z ≠ q) : ∃ a, (((T a).filter (G.Adj z)).card:ℝ) ≤ 14*D := by
    let f : Fin 3 → Fin n := ![p,q,z]
    have hinj : Function.Injective f := by intro i j h; fin_cases i <;> fin_cases j <;> simp [f] at h ⊢ <;> grind
    let e : Fin 3 ↪ Fin n := ⟨f,hinj⟩
    obtain ⟨a,hs⟩ := icoThreeCenterCap G c R D hf hed e
    let B := (T a).filter fun w => ∀ j, G.Adj (e j) w
    have sub : (T a).filter (G.Adj z) ⊆ B ∪ (miss p ∪ miss q) := by
      intro w hw; obtain ⟨hw,hz⟩ := Finset.mem_filter.mp hw
      by_cases h1 : G.Adj p w <;> by_cases h2 : G.Adj q w
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hw,fun j => by fin_cases j <;> assumption⟩)
      all_goals simp [miss,h1,h2]
    have sz := (Finset.card_le_card sub).trans ((Finset.card_union_le ..).trans (Nat.add_le_add_left (Finset.card_union_le ..) B.card))
    change B.card ≤ _ at hs
    have h1 := mroot (Or.inl rfl : p = p ∨ p = q)
    have h2 := mroot (Or.inr rfl : q = p ∨ q = q)
    have s1 : (((T a).filter (G.Adj z)).card:ℝ) ≤ B.card + ((miss p).card + (miss q).card : ℝ) := by exact_mod_cast sz
    have s2 : (B.card:ℝ) ≤ R.card + (9*(⌊D⌋₊:ℝ)+2) := by exact_mod_cast hs
    exact ⟨a,by linarith [Nat.floor_le (show 0 ≤ D by linarith)]⟩
  have direct (z : Fin n) (hz : z ∉ R) : (((T (c z)).filter (G.Adj z)).card:ℝ) ≤ 14*D := by
    apply le_trans _ (show icoEdDeg G c z ≤ 14*D by linarith [hed z hz]); unfold icoEdDeg
    apply Nat.cast_le.mpr; apply Finset.card_le_card
    intro w hw; obtain ⟨h,h'⟩ := Finset.mem_filter.mp hw
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inl ⟨(Finset.mem_filter.mp h).2,h'⟩⟩
  let k (z : Fin n) := if H : z ∈ R ∧ z ≠ p ∧ z ≠ q then (low z H.2.1 H.2.2).choose else c z
  have klow (z : Fin n) (h1 : z ≠ p) (h2 : z ≠ q) : (((T (k z)).filter (G.Adj z)).card:ℝ) ≤ 14*D := by
    by_cases hz : z ∈ R
    · simpa [k,hz,h1,h2] using (low z h1 h2).choose_spec
    · simpa [k,hz] using direct z hz
  let d := ⌊16*D⌋₊
  have cover (a) (w) (h : w ∈ P a) : k w = a := by
    obtain ⟨ht,hr⟩ := Finset.mem_sdiff.mp h
    simpa [k,hr] using (Finset.mem_filter.mp ht).2
  refine ⟨k,P,d,cover,?_,?_,?_⟩
  · intro a
    have sz : (T a).card ≤ (P a).card + R.card := Finset.card_le_card_sdiff_add_card
    have sz' : ((T a).card:ℝ) ≤ (P a).card + R.card := by exact_mod_cast sz
    have s := (abs_le.mp (hb a)).1
    have t : (d:ℝ) ≤ 16*D := Nat.floor_le (by linarith)
    exact_mod_cast (show 12*((d:ℝ)+1) < (P a).card by change -(D) ≤ ((T a).card:ℝ)-n/3 at s; linarith)
  · intro a z hh; apply Nat.le_floor
    by_cases h : z = p ∨ z = q
    · have h' : (P a).filter (fun w => ¬G.Adj z w) ⊆ miss z := fun w hw => Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hw).2⟩
      have t : (((P a).filter (fun w => ¬G.Adj z w)).card:ℝ) ≤ (miss z).card := by exact_mod_cast Finset.card_le_card h'
      linarith [mroot h]
    · have neq : k z ≠ a := by tauto
      have sub : (P a).filter (fun w => ¬G.Adj z w) ⊆ (Finset.univ \ T (k z)).filter (fun w => ¬G.Adj z w) := by
        intro w hw; obtain ⟨hw,he⟩ := Finset.mem_filter.mp hw
        have ha : c w = a := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hw).1).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun ht => neq (((Finset.mem_filter.mp ht).2).symm.trans ha)⟩,he⟩
      have t := icoRepCount G (T (k z)) z
      have s := (abs_le.mp (hb (k z))).1
      change -D ≤ ((T (k z)).card:ℝ)-n/3 at s
      have h' : (_:ℝ) ≤ _ := Nat.cast_le (α:=ℝ) |>.mpr (Finset.card_le_card sub)
      linarith [klow z (fun he => h (Or.inl he)) (fun he => h (Or.inr he)),hdeg z]
  · intro z hp hq
    have t := icoRepCount G (T (k z)) z
    have s := (abs_le.mp (hb (k z))).1
    change -D ≤ ((T (k z)).card:ℝ)-n/3 at s
    have pos : (0:ℝ) ≤ (((Finset.univ \ T (k z)).filter (fun w => ¬G.Adj z w)).card:ℝ) := Nat.cast_nonneg _
    linarith [klow z hp hq]
