import Lemmas.EvenArcCompletion
import Lemmas.HolePencilCounts
open Finset

theorem srHoleBalance {q s t L : ℕ} (he : Even q) (hc : s+t+1=q) (hl : s*(s-1)+t*(t-1)≤L) : (q-2)^2 ≤ 2*L := by
  obtain ⟨k,hk⟩ := he
  have go (s t : ℕ) (h : s<t) (hc : s+t+1=q) (hl : s*(s-1)+t*(t-1)≤L) : (q-2)^2 ≤ 2*L := by
    obtain ⟨d,hd⟩ : ∃ d, t = s+d+1 := ⟨t-s-1,by omega⟩
    have hs : s*(s-1)+s=s*s := by cases s <;> simp <;> ring
    have ht : t-1 = s+d := by omega
    have hq : q-2=s+s+d := by omega
    rw [ht,hd] at hl; rw [hq]; nlinarith only [hs,hl,Nat.zero_le (d*d),Nat.zero_le d]
  by_cases h : s<t
  · exact go s t h hc hl
  · exact go t s (by omega) (by omega) (by simpa [add_comm] using hl)

theorem srHoleOddSize {q s L : ℕ} (hq : 5 < q) (hc : q-1 ≤ 2*s) (hl : s*(s-1)≤L) : (q-1)*(q-3) ≤ 4*L := by
  have h1 : q-3 ≤ 2*(s-1) := by omega
  have h := Nat.mul_le_mul hc h1
  nlinarith only [h,hl]
