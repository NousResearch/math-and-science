import Lemmas.MaskAuxNoPath
open scoped Classical
noncomputable section

def icoMask {n : ℕ} (G : SimpleGraph (Fin n)) (U : Finset (Fin n)) (x : Fin n) := U.filter (fun h => G.Adj h x)
def icoMaskFiber {n : ℕ} (G : SimpleGraph (Fin n)) (U P : Finset (Fin n)) (x : Fin n) := P.filter (fun y => icoMask G U y = icoMask G U x)

theorem icoSmallMaskCard {n : ℕ} (G : SimpleGraph (Fin n)) (U P : Finset (Fin n)) (g : ℕ) : (P.filter (fun x => (icoMaskFiber G U P x).card < g)).card ≤ 2^U.card*(g-1) := by
  let bad := P.filter (fun x => (icoMaskFiber G U P x).card < g)
  have hmap (x : Fin n) (_ : x ∈ bad) : icoMask G U x ∈ U.powerset := Finset.mem_powerset.mpr (Finset.filter_subset _ _)
  have hsmall (s : Finset (Fin n)) (_ : s ∈ U.powerset) : (bad.filter (fun x => icoMask G U x = s)).card ≤ g-1 := by
    by_cases h : (bad.filter (fun x => icoMask G U x = s)).Nonempty
    · obtain ⟨x,hx⟩ := h
      obtain ⟨hbad,hx⟩ := Finset.mem_filter.mp hx
      have hxg := (Finset.mem_filter.mp hbad).2
      have hsub : bad.filter (fun y => icoMask G U y = s) ⊆ icoMaskFiber G U P x := by
        intro y hy
        obtain ⟨hyn,hy⟩ := Finset.mem_filter.mp hy
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hyn).1,hy.trans hx.symm⟩
      have := Finset.card_le_card hsub
      omega
    · simp [Finset.not_nonempty_iff_eq_empty.mp h]
  simpa only [Finset.card_powerset, Nat.mul_comm (g-1)] using Finset.card_le_mul_card_image_of_maps_to hmap (g-1) hsmall

theorem icoSampledMaskPath {n : ℕ} (G : SimpleGraph (Fin n)) (c : Fin n → Fin 3) (R U : Finset (Fin n)) (a b e : Fin 3) (hab : b ≠ a) (hae : e ≠ a) (hbe : e ≠ b) (D : ℝ) (hf : icoFree G) (hed : ∀ v ∉ R, icoEdDeg G c v ≤ D) : let B := icoPart c b \ R; let C := icoPart c e \ R; ∃ badB badC : Finset (Fin n), badB.card ≤ 2^U.card * (6*⌊D⌋₊+2) ∧ badC.card ≤ 2^U.card * (9*⌊D⌋₊+2) ∧ ∀ x ∈ B \ badB, ∀ y ∈ C \ badC, ¬ ∃ p : Fin 6 ↪ Fin n, (∀ i, p i ∈ (icoPart c a \ R) ∪ (icoMask G U x ∩ icoMask G U y)) ∧ ∀ k : Fin 5, G.Adj (p k.castSucc) (p k.succ) := by
  intro B C
  let bad (P : Finset (Fin n)) (g : ℕ) := P.filter (fun x => (icoMaskFiber G U P x).card < g)
  refine ⟨bad B (6*⌊D⌋₊+3), bad C (9*⌊D⌋₊+3), ?_, ?_, ?_⟩
  · exact icoSmallMaskCard G U B (6*⌊D⌋₊+3)
  · exact icoSmallMaskCard G U C (9*⌊D⌋₊+3)
  intro x hx y hy
  have good {P : Finset (Fin n)} {g : ℕ} {u : Fin n} (hu : u ∈ P \ bad P g) : g ≤ (icoMaskFiber G U P u).card := by
    rw [Finset.mem_sdiff] at hu
    exact le_of_not_gt (fun h => hu.2 (Finset.mem_filter.mpr ⟨hu.1, h⟩))
  have cover {u w h : Fin n} {P : Finset (Fin n)} (hu : h ∈ icoMask G U u) (hw : w ∈ icoMaskFiber G U P u) : G.Adj h w := by
    have hh : h ∈ icoMask G U w := (Finset.mem_filter.mp hw).2.symm ▸ hu
    exact (Finset.mem_filter.mp hh).2
  apply icoMaskAuxNoPath G c R _ (icoMaskFiber G U B x) (icoMaskFiber G U C y) a b e hab hae hbe D hf hed (Finset.filter_subset _ _) (Finset.filter_subset _ _) _ _ (good hx) (good hy)
  · intro h hh w hw
    exact cover (Finset.mem_inter.mp hh).1 hw
  · intro h hh w hw
    exact cover (Finset.mem_inter.mp hh).2 hw
