import Lemmas.CubicOrbit
import Lemmas.QuarticSupport
namespace E8So16InstantonComplex
open private qhom mass_step from Lemmas.QuarticBlocks
open private rg axeven ct rdev from Lemmas.QuarticSupport
def c3Count {n} (w : Fin n → Fin 4) (v : Fin 4) : ℕ := ∑ i, if w i = v then 1 else 0
def c3Admissible (w : Weight 3) : Prop := c3Count w 0 + c3Count w 3 ≤ 2 ∧ (c3Count w 1 + c3Count w 3)%2 = 0
lemma c3_match {u v : Weight 3} (h : c3Count u = c3Count v) (d : Bool) : (blockMatrix 1 d u).rank = (blockMatrix 1 d v).rank := by
  classical
  let e (x : Fin 4) : {i // u i = x} ≃ {i // v i = x} := Fintype.equivOfCardEq (by simpa only [Fintype.card_subtype,Finset.card_filter,c3Count] using congrFun h x)
  let σ := Equiv.ofFiberEquiv e
  have hh : v ∘ σ = u := by funext i; exact (e (u i) ((Equiv.sigmaFiberEquiv u).symm i).2).2
  rw [← hh]; exact block_perm_rank 1 _ _ _
lemma c3_count_sum {n} (w : Fin n → Fin 4) : ∑ v, c3Count w v = n := by unfold c3Count; rw [Finset.sum_comm]; simp
lemma c3_count_le {n} (w : Fin n → Fin 4) (v) : c3Count w v ≤ n := by
  calc _ ≤ ∑ _i : Fin n, 1 := Finset.sum_le_sum (fun i _ => by split <;> omega)
       _ = _ := by simp
private def ccol (a : Fin 128) (g : Fin 120) : Weight 3 := fun i => ⟨qbit a i + (quarticRelMass g i).val,by have := (quarticRelMass g i).isLt; unfold qbit; omega⟩
private lemma colOk (a : Fin 128) (g : Fin 120) : c3Admissible (ccol a g) := by
  let w := ccol a g
  have loc : ∀ (x : Fin 2) (r : Fin 3) (z : Fin 4), z.val = x.val + r.val → (if z=0 then 1 else 0)+(if z=3 then 1 else 0) ≤ rdev r.val := by decide +kernel
  have H := Finset.sum_le_sum (s:=Finset.univ) (fun (i : Fin 8) _ => loc ⟨qbit a i,Nat.mod_lt _ (by decide)⟩ (quarticRelMass g i) (w i) rfl)
  rw [Finset.sum_add_distrib] at H
  have ⟨hr,her⟩ := rg g
  refine ⟨H.trans hr,?_⟩
  have he (z : Fin 4) : z.val = (if z=1 then 1 else 0) + 2*(if z=2 then 1 else 0) + 3*(if z=3 then 1 else 0) := by fin_cases z <;> decide
  have hp := Finset.sum_congr (s₁:=Finset.univ) rfl (fun (i : Fin 8) _ => he (w i))
  simp only [Finset.sum_add_distrib,← Finset.mul_sum] at hp
  change (∑ i, (w i).val) = c3Count w 1 + 2*c3Count w 2 + 3*c3Count w 3 at hp
  have ht : (∑ i, (w i).val) = ct (qbit a) + ct (fun i => (quarticRelMass g i).val) := by simp [w,ccol,ct,Finset.sum_add_distrib]
  rw [ht] at hp; have ha := axeven a; change (c3Count w 1 + c3Count w 3)%2 = 0; omega
theorem cubic_rank_outside (d : Bool) (w : Weight 3) (h : ¬ c3Admissible w) : (blockMatrix 1 d w).rank = 0 := by
  have hz : blockMatrix 1 d w = 0 := by
    ext t c; obtain ⟨a,g⟩ := c; classical
    unfold blockMatrix rowFilter; simp only [LinearMap.coe_mk,AddHom.coe_mk,Matrix.zero_apply]
    split_ifs with hk
    · by_contra hn
      have hm := mass_step a (splitForm g) t hn _ (qhom g)
      have eq : w = ccol a g := by funext i; exact Fin.ext ((hk.2 i).symm.trans (hm i))
      exact h (eq ▸ colOk a g)
    · rfl
  rw [hz,Matrix.rank_zero]
end E8So16InstantonComplex
