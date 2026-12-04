import Lemmas.SLMachineOutput
import Lemmas.SLTrialInvWidth
namespace V7.SL.Machine
open Ctrl.Price
/-- The remaining width obligation is only for trial inputs that the controller actually uses. -/
def TrialWidths (D L : ℕ) := ∀ N : ℕ, 4≤N → ∀ t : Trial.Mem, let n := N.size; let U := V7.cutoff D N; let W := L*(n+1); Trial.fits W t → t 0=N → t 1=U → t 2=n → 2≤t 3 → t 3≤n^6 → 1≤t 4 → t 4≤n^6 → 1≤t 5 → t 5≤U → t 6<N → Trial.writes W Trial.trialCode t
lemma trialUnitBudget (D N : ℕ) (v : Trial.Mem) (h0 : v 0=N) (h1 : v 1=V7.cutoff D N) (h2 : v 2=N.size) : Trial.work Trial.trialCode v ≤ (6000*(D+5))*(N.size+1)^3*V7.cutoff D N := by
  have h := Trial.trialWork v;rw [h0,h1,h2] at h
  let n:=N.size;let U:=V7.cutoff D N
  have hu : 0<U := by unfold U V7.cutoff;positivity
  have hU : U.size≤D*n+1 := Init.cutoffWidth D N
  have hx := Init.size_sum U 3
  change (U+3).size ≤ max U.size 2+1 at hx
  have hs : (U+3).size+1 ≤ (D+5)*(n+1) := by rw [Nat.add_mul,Nat.mul_add];omega
  calc _ ≤ 1000*(U+1)*(n+3)*((U+3).size+1)*(n+1) := h
       _ ≤ 1000*(2*U)*(3*(n+1))*((D+5)*(n+1))*(n+1) := by gcongr <;> omega
       _ = _ := by change _ = (6000*(D+5))*(n+1)^3*U;ring

theorem ofTrialWidths (D L : ℕ) (large : D+8≤L) (widths : TrialWidths D L) : ∃ (P : StackProg) (K b : ℕ), ∀ N : ℕ, 4≤N → ∃ s : ℕ, s ≤ K*(N.size+1)^b*(cutoff D N)^3 ∧ stackOutputs P N s (search D N) := by
  let S := 6000*(D+5)
  obtain ⟨P,hP⟩ := exactOutputs D
  refine ⟨P,4*(200*(4*L+2)^2*S+40000*(4*L+2)^2),13+3+2*1,fun N hN => ?_⟩
  let W := L*(N.size+1)
  have t : TrialWork N (cutoff D N) N.size W (S*(N.size+1)^3*cutoff D N) := by
    intro v f h0 h1 h2 h3 h3' h4 h4' h5 h5' h6
    exact ⟨widths N hN v f h0 h1 h2 h3 h3' h4 h4' h5 h5' h6,trialUnitBudget D N v h0 h1 h2⟩
  have hh : Init.width D N ≤ W := Nat.mul_le_mul_right _ large
  have hw : W≤L*(N.size+1)^1 := by simp [W]
  obtain ⟨s,hs,eq⟩ := hP N (by omega)
  exact ⟨s,hs.trans (exactPrice (by omega) hh hw t).2,eq⟩
end V7.SL.Machine
