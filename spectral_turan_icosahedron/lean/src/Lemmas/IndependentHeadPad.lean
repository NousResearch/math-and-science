import Lemmas.ExtendPartial
import Lemmas.MaskAuxNoPath
open SpectralTuranIcosahedron

def icoHeadPart : Fin 12 → Fin 3 := ![0,1,2,1,2,0,0,1,0,0,1,2]
def icoHeadSeed : Finset (Fin 12) := {0,5,6,8,9,1,7}
def icoHeadTips : Finset (Fin 12) := {5,9,7}
private def samePair (i j a b : Fin 12) := (i = a ∧ j = b) ∨ (i = b ∧ j = a)
private def internal (i j : Fin 12) := samePair i j 0 5 ∨ samePair i j 5 6 ∨ samePair i j 8 9 ∨ samePair i j 1 7
private theorem hcert : ∀ i j : Fin 12, icosaAdj i j = true → (icoHeadPart i = icoHeadPart j → internal i j) ∧ (i ∉ icoHeadTips ∨ j ∉ icoHeadTips) ∧ (i ∉ icoHeadSeed → icoHeadPart i ≠ icoHeadPart j) := by
  unfold internal samePair
  decide

open scoped Classical
theorem icoIndependentHeadPad {n : ℕ} (G : SimpleGraph (Fin n)) (c : Fin n → Fin 3) (R : Finset (Fin n)) (D : ℝ) (hed : ∀ v ∉ R, icoEdDeg G c v ≤ D) (hbig : ∀ a, 12*(⌊D⌋₊+1) < (icoPart c a \ R).card) (f : Fin 12 → Fin n) (hin : Set.InjOn f icoHeadSeed) (hpart : ∀ i ∈ icoHeadSeed, f i ∈ icoPart c (icoHeadPart i) \ R) (h05 : G.Adj (f 0) (f 5)) (h56 : G.Adj (f 5) (f 6)) (h89 : G.Adj (f 8) (f 9)) (h17 : G.Adj (f 1) (f 7)) (hcross : ∀ i ∈ icoHeadSeed, ∀ j ∈ icoHeadSeed, icoHeadPart i ≠ icoHeadPart j → (i ∉ icoHeadTips ∨ j ∉ icoHeadTips) → G.Adj (f i) (f j)) : ∃ F : Fin 12 ↪ Fin n, (∀ i ∈ icoHeadSeed, F i = f i) ∧ ∀ i j, icosahedronGraph.Adj i j → G.Adj (F i) (F j) := by
  let P (i : Fin 12) := icoPart c (icoHeadPart i) \ R
  have hedge (i : Fin 12) (hi : i ∈ icoHeadSeed) (j : Fin 12) (hj : j ∈ icoHeadSeed) (hij : icosahedronGraph.Adj i j) : G.Adj (f i) (f j) := by
    obtain ⟨hp, ht, _⟩ := hcert i j hij.2
    by_cases h : icoHeadPart i = icoHeadPart j
    · rcases hp h with h | h | h | h <;> rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> first | assumption | exact h05.symm | exact h56.symm | exact h89.symm | exact h17.symm
    · exact hcross i hi j hj h ht
  have hm (i : Fin 12) (hi : i ∉ icoHeadSeed) (j : Fin 12) (hji : icosahedronGraph.Adj j i) (v : Fin n) (hv : v ∈ P j) : ((P i).filter (fun w => ¬G.Adj v w)).card ≤ ⌊D⌋₊ := by
    have hcol : c v = icoHeadPart j ∧ v ∉ R := by simpa [P,icoPart] using hv
    apply Nat.le_floor
    apply (icoCrossMissEdDeg G c v (P i) ?_).trans (hed v hcol.2)
    intro w hw
    have hcolw : c w = icoHeadPart i ∧ w ∉ R := by simpa [P,icoPart] using hw
    rw [hcol.1,hcolw.1]
    exact (hcert i j hji.symm.2).2.2 hi
  obtain ⟨F,hF,_,hG⟩ := icoExtendPartial G icoHeadSeed f (fun i v => v ∈ P i) P hpart hin hedge (fun _ _ _ hv => hv) (fun i _ => hbig (icoHeadPart i)) hm
  exact ⟨F,hF,hG⟩
