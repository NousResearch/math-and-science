import Lemmas.CMIdealFamily
import Lemmas.CMComplexReduction
import Lemmas.CMModel
open Polynomial
namespace V7
/-- The finite-field conclusion with the exact two complex and two residue exceptions, conditional only on explicitly stated product, separation and local-prime data. -/
theorem cmResidueFamily (hsep : CMHighSeparation) {p:ℕ} [Fact p.Prime] (hp : 3 < p) (t : ℤ) (ht : (t:ZMod p)≠0) (hD : 0 < 4*(p:ℝ)-(t:ℝ)^2) (L:Finset ℕ) (hL : ∀ l ∈ L, 0 < l ∧ l < p ∧ (l:ℝ) < Real.sqrt (4*(p:ℝ)-(t:ℝ)^2)/2 ∧ ∃ r : ZMod l, r^2-(t:ZMod l)*r+p=0) (F : R6[X]) (P : (R6[X])[X]) (hF : FProduct p F) (hP : CProduct p P) (f : R6 →+* ZMod p) (hm : (-F).Monic) (hf : F.map f = -((X^p-X)^2)) (hpoly : ∀ a b : ZMod p, disc a b ≠ 0 → ∀ v : ZMod p, P.eval₂ (eval₂RingHom f (jInv a b)) v = v^(p+1)-v*w a b^p*g a b*hasse p a b^2) : ∃ S : Finset (ZMod p), L.card ≤ S.card+4 ∧ ∀ j ∈ S, j≠0 ∧ j≠1728 ∧ ∃ a b : ZMod p, disc a b ≠ 0 ∧ jInv a b=j ∧ hasse p a b^2=(t:ZMod p)^2 := by
  classical
  obtain ⟨J,β,γ,hJ,hbg,hsg,hdiv,hpair⟩ := cmIdealFamily hsep t ht hD L hL F P hF hP
  obtain ⟨k,hinj,hr⟩ := cmComplexReduction f F P hm hf (fun s:J => s.val) hdiv t β γ hbg hsg hpair
  let T := Finset.univ.image k
  let E : Finset (ZMod p) := {0,1728}
  refine ⟨T \ E,?_,?_⟩
  · have H : T.card = J.card := by simp [T,Finset.card_image_of_injective _ hinj]
    have he := Finset.card_sdiff_add_card_inter T E
    have hb : (T ∩ E).card ≤ 2 := (Finset.card_le_card Finset.inter_subset_right).trans Finset.card_le_two
    omega
  · intro j hj
    obtain ⟨hmj,hne⟩ := Finset.mem_sdiff.mp hj
    obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp hmj
    have h0 : k s ≠ 0 := fun h => hne (by simp [E,h])
    have h1 : k s ≠ 1728 := fun h => hne (by simp [E,h])
    exact ⟨h0,h1,cmModel hp (k s) t h0 h1 ht P f (hr s) hpoly⟩
end V7
