import Lemmas.ArithmeticMacros
import Lemmas.StackSearchOrder
import Lemmas.SLRowsReduction
import Lemmas.SLCurveCert19
import Lemmas.SLTickCert19
import Lemmas.SLScalarCert19
import Lemmas.SLRowsCert19
import Lemmas.SLStartCore19
namespace V7
open SL SL.Machine SL.Trial.Width19
set_option maxRecDepth 8000
private theorem controllerWidths (D : ℕ) : TrialWidths D (3*(D+8)) := by
  intro N hN v
  dsimp only
  intro hf h0 h1 h2 _hs h3 _ha h4 _hj h5 h6
  let L := (D+8)*(N.size+1)
  let W := (3*(D+8))*(N.size+1)
  have nh : 0 < v 0 := by omega
  have hn : N.size ≤ L := by dsimp [L]; ring_nf; omega
  have ha : (v 4).size ≤ L := by
    apply (Nat.size_le_size h4).trans
    have H := Init.size_power N.size 6
    have H' := Init.size_self_le N.size
    dsimp [L]; ring_nf; omega
  have hL : 3≤L := by dsimp [L]; ring_nf; omega
  have hw : 2*L+3≤W := by dsimp [L,W]; ring_nf; omega
  let t := Trial.preCode.eval (Trial.start.eval v)
  have hcore := startCore19 L v nh (h0 ▸ hn) ha
  obtain ⟨hc, h2t, h8t, h9t⟩ : Core L t ∧ t 2=v 2 ∧ t 8=3 ∧ t 9=v 1-2 := hcore
  have hcur : (t 8+t 9).size ≤ L := by
    rw [h8t,h9t,h1]
    apply (Nat.size_le_size (show 3 + (cutoff D N - 2) ≤ 3+cutoff D N by omega)).trans
    have h := Init.size_sum 3 (cutoff D N)
    change (3+cutoff D N).size ≤ max 2 (cutoff D N).size+1 at h
    have hu := Init.cutoffWidth D N
    dsimp [L]; ring_nf; omega
  have ht2 : (t 2).size≤L := by rw [h2t,h2]; exact (Init.size_self_le _).trans hn
  have sc := scalarCert19 L W hL hw (tickCert19 L W hL hw (curveCert19 L W hL hw))
  exact trialWidthFromRows D N hN v h0 h1 h2 h3 h4 h5 h6 hf (rowsCert19 L W hL hw sc t hc ht2 hcur)

theorem stackSource (D : ℕ) : ∃ (P : StackProg) (K b : ℕ), ∀ N : ℕ, 4 ≤ N → ∃ s : ℕ, s ≤ K*(N.size+1)^b*(cutoff D N)^3 ∧ stackOutputs P N s (search D N) :=
  ofTrialWidths D (3*(D+8)) (by omega) (controllerWidths D)
end V7
