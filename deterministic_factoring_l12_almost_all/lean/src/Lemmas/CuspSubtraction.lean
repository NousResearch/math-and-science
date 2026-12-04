import Lemmas.CuspProductInvariance
import Lemmas.CuspProductFourier
namespace V7
noncomputable section
def FProduct (p : ℕ) (F : Polynomial R6) := ∀ z : ℂ, 0 < z.im → F.eval₂ rc (jp z) = ∏ i : Fin (p+1), (jp z-jp (branch p i z))
def CProduct (p : ℕ) (C : Polynomial (Polynomial R6)) := ∀ z : ℂ, 0 < z.im → ∀ V : ℂ, C.eval₂ (Polynomial.eval₂RingHom rc (jp z)) V = ∏ i : Fin (p+1), (V-w (aa z) (bb z)*(if i.val = p then (p:ℂ)^2 else 1)*g (aa (branch p i z)) (bb (branch p i z)))
theorem cuspProducts (p : ℕ) [Fact p.Prime] (hp : 3 < p) : ∃ F C, FProduct p F ∧ CProduct p C := by
  obtain ⟨hdi,hci⟩ := cuspProductInvariance p hp
  obtain ⟨hde,hce⟩ := cuspProductFourier p hp
  exact cuspProductAssembly p (by omega) hdi hde hci hce
end
end V7
