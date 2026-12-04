import Lemmas.GeneralRdv
import Lemmas.GrowthCost
import Lemmas.PivotDensity
namespace RendezvousKSets
variable {n : ℕ} {α : Type} [Fintype α]

theorem rdv_strong_bound (A : DFA n α) (hs : IsSynchronizing A) (route : ∀ i j : Fin n, ∃ w : List α, w.length ≤ n ∧ applyWord A w i = j) (k : ℕ) (hk : 3 ≤ k) (hkn : k < n) : ∃ L : ℕ, HasRendezvous A k L ∧ (L:ℝ) ≤ ((k:ℝ)+2)*growthPrice k n := by
  classical
  have comp (S : Finset (Fin n)) (hc : 2 ≤ S.card) : ∃ v : List α, v.length ≤ (n-S.card+2).choose 2 ∧ ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ applyWord A v a = applyWord A v b := by
    obtain ⟨v,hv,he⟩ := frankl_pin A hs S hc
    have no : ¬Set.InjOn (applyWord A v) (↑S : Set (Fin n)) := fun hi => he.ne (Finset.card_image_of_injOn hi)
    unfold Set.InjOn at no; push Not at no
    obtain ⟨a,ha,b,hb,eq,ne⟩ := no
    exact ⟨v,hv,a,ha,b,hb,ne,eq⟩
  let d := ⌈pivotFraction*(n:ℝ)⌉₊
  have dn : d ≤ n-1 := by
    apply Nat.ceil_le.mpr
    rw [Nat.cast_sub (by omega : 1 ≤ n)]; push_cast
    have b := mul_le_mul_of_nonneg_right pivot_constants.2.1 (by positivity : 0 ≤ (n:ℝ))
    have nn : (3:ℝ) ≤ n := by exact_mod_cast (show 3 ≤ n by omega)
    linarith
  obtain ⟨q,N,hq,hD,hshort⟩ := pivot_density A hs (by omega) d (by omega)
  have Dn : N.card ≤ n := by simpa using N.card_le_univ
  have pricePos : 0 ≤ growthPrice k n := by unfold growthPrice; have := pivot_constants.2.2.1; positivity
  have step (s L : ℕ) (hpos : 0 < s) (hsk : s < k) (hw : HasRendezvous A s L) : ∃ j E : ℕ, 0 < j ∧ j ≤ 4 ∧ HasRendezvous A (s+j) (L+E) ∧ (E:ℝ) ≤ (j:ℝ)*growthPrice k n := by
    obtain ⟨c2,c3,c4⟩ := growth_cost hk hsk (d:=d) rfl hD Dn
    rcases rdv_growth_branches A s L n (n.choose 2) ((n*d+1)/2) hpos (by omega) hw q N hq hshort route (pair_merge_bound A hs) comp with ⟨small,ha⟩ | hb | hc
    · refine ⟨2,(s+2).choose 2+n+n.choose 2,by decide,by decide,?_,c2 small⟩
      simpa only [Nat.add_assoc] using ha
    · refine ⟨3,(s+2).choose 2+n+(n*d+1)/2+n.choose 2,by decide,by decide,?_,c3⟩
      simpa only [Nat.add_assoc] using hb
    · refine ⟨4,(s+2).choose 2+n+(n-(N.card-s-2)+2).choose 2+n.choose 2,by decide,by decide,?_,c4⟩
      simpa only [Nat.add_assoc] using hc
  have finish (m s L : ℕ) (hm : k-s=m) (hpos : 0 < s) (hcap : s ≤ k+3) (hw : HasRendezvous A s L) (hp : (L:ℝ) ≤ ((s:ℝ)-1)*growthPrice k n) : ∃ J : ℕ, HasRendezvous A k J ∧ (J:ℝ) ≤ ((k:ℝ)+2)*growthPrice k n := by
    induction m using Nat.strong_induction_on generalizing s L with
    | h m ih =>
      by_cases done : k ≤ s
      · obtain ⟨w,p,h₁,h₂⟩ := hw
        have cap : (s:ℝ) ≤ k+3 := by exact_mod_cast hcap
        exact ⟨L,⟨w,p,h₁,done.trans h₂⟩,hp.trans (mul_le_mul_of_nonneg_right (by linarith) pricePos)⟩
      · obtain ⟨j,E,hj,hj',next,he⟩ := step s L hpos (by omega) hw
        apply ih (k-(s+j)) (by omega) (s+j) (L+E) rfl (by omega) (by omega) next
        push_cast; nlinarith only [hp,he]
  let x : Fin n := ⟨0,by omega⟩
  have start : HasRendezvous A 1 0 := ⟨[],x,by simp,Finset.card_pos.mpr ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩⟩⟩
  exact finish _ 1 0 rfl (by decide) (by omega) start (by simp)
end RendezvousKSets
