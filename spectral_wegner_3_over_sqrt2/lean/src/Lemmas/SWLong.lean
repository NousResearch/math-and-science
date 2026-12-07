import Lemmas.SWReinsert
import Lemmas.SWSlots
import Lemmas.SWSmallPower
import Lemmas.SWCapacity
import Lemmas.SWUnitLarge
import Lemmas.SWHalfFits
import Lemmas.SWFiniteFits
import Lemmas.SWExceptionalColor
open SpectralWegner3Sqrt2
theorem swLong {n L k : ℕ} {G : SimpleGraph (Fin n)} {h : Fin L → ℕ} (M : SWModel G L h) (kpos : 1 ≤ k) (r : ℝ) (hr : 2 ≤ r) (hu : r ≤ 3/Real.sqrt 2) (hs : SpectralRadiusLe G r) (hp : swPacked L h) (hl : 2*k+2 ≤ L) : swWin G k r := by
  have plain := swPlainCycle k kpos r hr
  by_cases small : k ≤ 4 ∨ swTier h = 0
  · exact swReinsert M r hs (swSmallPower M kpos hl hp small) plain
  let B := swTier h
  have hB : 1 ≤ B ∧ B ≤ 4 := by dsimp [B,swTier] at *; omega
  have hk : 5 ≤ k := by omega
  have hT : 1 ≤ swT k B ∧ 2*swT k B < k := by unfold swT; split <;> omega
  have htier (i : Fin L) : min (h i) ((k-1)/2) ≤ swT k B := by
    unfold swT; split
    · omega
    · have hsup := Finset.le_sup (f:=h) (Finset.mem_univ i)
      dsimp [B,swTier] at *
      omega
  have fit (p : ℕ) (H : swFits L k B p) : swWin G k r := by
    rcases H with ⟨hd,hp',ha,ha',hbudget⟩
    have slots := swSlots M hp hl hT htier hd hp' ⟨ha,ha'⟩
    obtain ⟨m,A,D,hA,hD,hmax⟩ := swCapacity M kpos r hr hs
    exact swReinsert M r hs slots ⟨m,A,D,hA,hD,le_trans hbudget hmax⟩
  by_cases hlong : 6*(k+1) ≤ L
  · exact fit _ (swHalfFits k L B hk hl hB (Or.inl hlong))
  by_cases hlarge : 500 ≤ k
  · by_cases h2 : 2 ≤ B
    · exact fit _ (swHalfFits k L B hk hl hB (Or.inr ⟨hlarge,h2⟩))
    · exact swReinsert M r hs (swUnitLarge M r hu hs hp hlarge hl (show B=1 by omega)) plain
  rcases swFiniteFits k L B ⟨hk,by omega⟩ ⟨hl,by omega⟩ hB with he|⟨p,hp'⟩
  · exact swReinsert M r hs (swExceptionalColor M hp he) plain
  · exact fit p hp'
