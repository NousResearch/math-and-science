import Lemmas.TripleLow
import Lemmas.TripleBalanced
namespace RendezvousKSets
variable {n : ℕ} {α : Type} [Fintype α]
private theorem rank_budget (m r : ℕ) (hm : 2 ≤ m) (hr : r ≤ m) :
    let B := (3-Real.sqrt 5)/4*(m:ℝ)^2 + (3/2:ℝ)*m
    ((r:ℝ) ≤ (Real.sqrt 5 - 1)/2*m → ((m+(r+1).choose 2:ℕ):ℝ) ≤ B) ∧
    ((Real.sqrt 5 - 1)/2*m ≤ (r:ℝ) → ((m+1+m*(m-r)/2:ℕ):ℝ) ≤ B) := by
  dsimp only
  let p := (Real.sqrt 5 - 1)/2
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)
  have hs0 := Real.sqrt_nonneg 5
  have he : p^2 = (3-Real.sqrt 5)/2 := by dsimp [p]; nlinarith
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hr' : (r:ℝ) ≤ m := by exact_mod_cast hr
  constructor
  · intro h
    have hb : (r:ℝ) ≤ p*m := h
    have hh := mul_self_le_mul_self (show (0:ℝ) ≤ r by positivity) hb
    have hsq : (r:ℝ)^2 ≤ ((3-Real.sqrt 5)/2)*(m:ℝ)^2 := by rw [← he]; nlinarith only [hh]
    rw [Nat.choose_two_right]
    simp only [Nat.add_sub_cancel, Nat.cast_add]
    have hd := Nat.cast_div_le (α := ℝ) (m := (r+1)*r) (n := 2)
    push_cast at hd ⊢
    linarith
  · intro h
    have hb := mul_le_mul_of_nonneg_right h (show (0:ℝ) ≤ m by positivity)
    have hd := Nat.cast_div_le (α := ℝ) (m := m*(m-r)) (n := 2)
    push_cast [Nat.cast_sub hr] at hd ⊢
    nlinarith only [hb, hd, hm']

theorem rdv3_closed_bound (A : DFA n α) (hn : 5 ≤ n) (hs : IsSynchronizing A)
    (C : Finset (Fin n)) (hc : 3 ≤ C.card) (hC : ∀ a x, x ∈ C → A.step a x ∈ C)
    (hreach : ∀ x ∈ C, ∀ y ∈ C, ∃ w : List α, w.length < C.card ∧ applyWord A w x = y)
    (hpin : ∀ T ⊆ C, 2 ≤ T.card → ∃ v : List α, v.length ≤ (C.card - T.card + 2).choose 2 ∧
      (T.image (applyWord A v)).card < T.card) :
    ∃ L : ℕ, HasRendezvous A 3 L ∧ (L:ℝ) ≤ (3-Real.sqrt 5)/4*(n:ℝ)^2 + (3/2:ℝ)*n := by
  classical
  let m := C.card
  let P (r : ℕ) := ∃ w : List α, w.length ≤ m ∧ (C.image (applyWord A w)).card = r
  have hP : ∃ r, P r := ⟨_,[],by simp,rfl⟩
  let r := Nat.find hP
  obtain ⟨u,hu,hr⟩ := Nat.find_spec hP
  change (C.image (applyWord A u)).card = r at hr
  have rmin (w : List α) (h : w.length ≤ m) : r ≤ (C.image (applyWord A w)).card :=
    Nat.find_min' hP (show P _ from ⟨w,h,rfl⟩)
  have rm : r ≤ m := hr ▸ Finset.card_image_le
  have mn : m ≤ n := by simpa [m] using Finset.card_le_univ C
  have hc' : 3 ≤ m := hc
  have hsqrt := Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)
  have hs0 := Real.sqrt_nonneg 5
  have hn' : (5:ℝ) ≤ n := by exact_mod_cast hn
  have hcoef : (1:ℝ)/8 ≤ (3-Real.sqrt 5)/4 := by nlinarith
  have mnr : (m:ℝ) ≤ n := by exact_mod_cast mn
  have mh : 0 ≤ (m:ℝ) := by positivity
  have Bmono : (3-Real.sqrt 5)/4*(m:ℝ)^2 + (3/2:ℝ)*m ≤ (3-Real.sqrt 5)/4*(n:ℝ)^2 + (3/2:ℝ)*n := by gcongr
  have quick : (2*(n:ℝ)) ≤ (3-Real.sqrt 5)/4*(n:ℝ)^2 + (3/2:ℝ)*n := by
    nlinarith only [mul_nonneg (show (0:ℝ) ≤ n by positivity) (show (0:ℝ) ≤ n-4 by linarith),mul_nonneg (show 0 ≤ (3-Real.sqrt 5)/4 - 1/8 by linarith) (sq_nonneg (n:ℝ))]
  by_cases small : 2*r < m
  · have early : HasRendezvous A 3 u.length := by
      by_contra hn'
      have cap (q : Fin n) : (C.filter (fun z => applyWord A u z = q)).card ≤ 2 := by
        by_contra! hbig
        exact hn' ⟨u,q,le_rfl,(show 3 ≤ _ from hbig).trans (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ C)))⟩
      have h := Finset.card_le_mul_card_image (f := applyWord A u) C 2 (fun q _ => cap q)
      change m ≤ 2 * _ at h; omega
    exact ⟨_,early,(show (u.length:ℝ) ≤ 2*n by exact_mod_cast (show u.length ≤ 2*n by omega)).trans quick⟩
  by_cases half : m = 2*r
  · have adj := rdv3_half_rank A hs C hc hC u (by simpa only [hr] using half)
    exact ⟨_,adj,(show ((u.length+(n-1):ℕ):ℝ) ≤ 2*n by exact_mod_cast (show u.length+(n-1) ≤ 2*n by omega)).trans quick⟩
  have hr2 : 2 ≤ r := by omega
  obtain ⟨lo,hi⟩ := rank_budget m r (by omega) rm
  by_cases bal : (Real.sqrt 5-1)/2*m ≤ (r:ℝ)
  · obtain ⟨L,hL,hb⟩ := rdv3_high_rank A hs C (by omega) hC hreach r hr2 rmin
    exact ⟨_,hL,(show (L:ℝ) ≤ ((m+1+m*(m-r)/2:ℕ):ℝ) by exact_mod_cast hb).trans ((hi bal).trans Bmono)⟩
  · have rlt : r < m := by
      by_contra! h; have eq : r = m := by omega
      have hm0 : (0:ℝ) ≤ m := by positivity
      have hc1 : (Real.sqrt 5-1)/2 ≤ 1 := by nlinarith
      exact bal (by simpa [eq] using mul_le_mul_of_nonneg_right hc1 hm0)
    obtain ⟨L,hL,hb⟩ := rdv3_low_rank A C hc u r hr rlt (fun T hT => hpin T (hT.trans (Finset.image_subset_iff.mpr (fun z hz => rdv3_word_closed A hC u hz))))
    have hne : 2*r ≠ C.card := Ne.symm half
    simp [hne] at hb
    have hLm : L ≤ m+(r+1).choose 2 := hb.trans (Nat.add_le_add_right hu _)
    exact ⟨_,hL,(show (L:ℝ) ≤ ((m+(r+1).choose 2:ℕ):ℝ) by exact_mod_cast hLm).trans ((lo (le_of_not_ge bal)).trans Bmono)⟩
end RendezvousKSets
