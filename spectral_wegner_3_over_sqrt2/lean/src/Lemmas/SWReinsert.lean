import Lemmas.SWDeepOrder
import Lemmas.SWGreedy
open SpectralWegner3Sqrt2
private theorem maxClique {n : ℕ} (A : SimpleGraph (Fin n)) : ∃ C, IsCliqueIn A C ∧ ∀ D, IsCliqueIn A D → D.card ≤ C.card := by
  classical
  let s := (Finset.univ : Finset (Finset (Fin n))).filter (IsCliqueIn A)
  have he : (∅ : Finset (Fin n)) ∈ s := by simp [s, IsCliqueIn]
  obtain ⟨C,hC,hmax⟩ := s.exists_max_image Finset.card ⟨∅,he⟩
  exact ⟨C,(Finset.mem_filter.mp hC).2,fun D hD => hmax D (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hD⟩)⟩
private theorem monoOn {n a b : ℕ} {A : SimpleGraph (Fin n)} {S : Finset (Fin n)} (h : swOn A S a) (hle : a ≤ b) : swOn A S b := by
  obtain ⟨f,hf⟩ := h
  exact ⟨fun u => (f u).castLE hle,fun u v huv he => hf u v huv (Fin.ext (congrArg (fun x : Fin b => x.val) he))⟩
theorem swReinsert {n L k c : ℕ} {G : SimpleGraph (Fin n)} {h : Fin L → ℕ} (M : SWModel G L h) (r : ℝ) (hs : SpectralRadiusLe G r) (hc : swOn (graphPower G k) (swKeep M k) c) (hw : swAdmits k r c) : swWin G k r := by
  obtain ⟨C,hC,hmax⟩ := maxClique (graphPower G k)
  obtain ⟨m,H,D,hH,hD,hcD⟩ := hw
  by_cases h : C.card ≤ D.card
  · exact ⟨m,H,D,hH,hD,swGreedy _ _ _ (monoOn hc hcD) (swDeepOrder M) (fun E hE => le_trans (hmax E hE) h)⟩
  · exact ⟨n,G,C,hs,hC,swGreedy _ _ _ (monoOn hc (by omega)) (swDeepOrder M) hmax⟩
