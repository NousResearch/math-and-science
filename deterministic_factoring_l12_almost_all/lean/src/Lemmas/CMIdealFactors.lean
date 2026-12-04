import Lemmas.CMSelfBranch
import Lemmas.CMDoubleBranch
open UpperHalfPlane Polynomial
open scoped ModularForm MatrixGroups
namespace V7
noncomputable section
private theorem cmBoth {p:ℕ} [Fact p.Prime] (t r l k : ℤ) (hdiv : r^2-t*r+p=l*k) (hl:(l:ZMod p)≠0) (ht:(t:ZMod p)≠0) (β : ℂ) (z : ℍ) (hz : l*(z:ℂ)+r=β) (hβ : β^2-(t:ℂ)*β+p=0) : ∃ i j : Fin (p+1), i ≠ j ∧ jp (branch p i z)=jp z ∧ jp (branch p j z)=jp z ∧ cuspRoot p i z=β^2*(jp z*(jp z-1728)) ∧ cuspRoot p j z=((t:ℂ)-β)^2*(jp z*(jp z-1728)) := by
  have hdC : (r:ℂ)^2-t*r+p=l*(k:ℂ) := by exact_mod_cast hdiv
  have hlC : (l:ℂ)≠0 := by exact_mod_cast (fun H : l=0 => hl (by simp [H]))
  have hfix : ((l:ℂ)*z+r)*z = ((t-r:ℤ):ℂ)*z+↑(-k) := by
    push_cast
    apply mul_left_cancel₀ hlC
    rw [←hz] at hβ
    linear_combination hβ - hdC
  obtain ⟨i,hi,hiw,hiidx⟩ := cmSelfBranch (p:=p) (t-r) (-k) l r (by linear_combination -hdiv) hl z hfix
  have hfix' : ((-l:ℤ)*(z:ℂ)+(t-r:ℤ))*z = (r:ℂ)*z+k := by push_cast at hfix ⊢; linear_combination -hfix
  obtain ⟨j,hj,hjw,hjidx⟩ := cmSelfBranch (p:=p) r k (-l) (t-r) (by linear_combination -hdiv) (by simpa using hl) z hfix'
  refine ⟨i.castSucc,j.castSucc,?_,hi,hj,?_,?_⟩
  · intro H
    have H' := congrArg (fun a : Fin (p+1) => (a.val:ZMod p)) H
    change (i.val:ZMod p)=(j.val:ZMod p) at H'
    rw [hiidx,hjidx] at H';push_cast at H'; field_simp [hl] at H'; apply ht; linear_combination -H'
  · rw [←hz]; exact hiw
  · convert hjw using 1; push_cast; rw [←hz];ring
/-- The basis (l,β-r) is the explicit quadratic ideal; the two conjugate endomorphisms have distinct fixed branches. -/
theorem cmIdealFactors {p:ℕ} [Fact p.Prime] (t r : ℤ) (l : ℕ) (hl : (l:ZMod p)≠0) (ht : (t:ZMod p)≠0) (hr : (l:ℤ) ∣ r^2-t*r+p) (β : ℂ) (z : ℍ) (hz : l*(z:ℂ)+r=β) (hβ : β^2-(t:ℂ)*β+p=0) (F : R6[X]) (P : (R6[X])[X]) (hF : FProduct p F) (hP : CProduct p P) : (jp z ≠ 0 → jp z ≠ 1728 → (X-C (jp z))^2 ∣ F.map rc) ∧ ∀ b : ℂ, b=β ∨ b=(t:ℂ)-β → P.eval₂ (eval₂RingHom rc (jp z)) (b^2*(jp z*(jp z-1728)))=0 := by
  obtain ⟨k,hk⟩ := hr
  obtain ⟨i,j,hij,hi,hj,hiw,hjw⟩ := cmBoth (p:=p) t r l k hk (by simpa using hl) ht β z (by simpa using hz) hβ
  refine ⟨fun h0 h1 => cmDoubleBranch (Fact.out : Nat.Prime p).pos F hF z h0 h1 i j hij hi hj,?_⟩
  intro b hb
  rw [hP _ z.im_pos]
  change (∏ a : Fin (p+1), (b^2*(jp z*(jp z-1728))-cuspRoot p a z))=0
  rcases hb with rfl|rfl
  · exact Finset.prod_eq_zero (i:=i) (Finset.mem_univ _) (sub_eq_zero.mpr hiw.symm)
  · exact Finset.prod_eq_zero (i:=j) (Finset.mem_univ _) (sub_eq_zero.mpr hjw.symm)
end
end V7
