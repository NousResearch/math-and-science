import Lemmas.SRNormIntegral
import Lemmas.SRHermitianBaseFree
open scoped Classical
noncomputable section
variable (F K : Type) [Field F] [Fintype F] [Field K] [Fintype K] [Algebra F K]
local notation "q" => (Fintype.card F : ℤ)

def srNetScore (H : Fin 3 → K → K → K → F) (l : Fin 3 → F) : ℤ := ∑ t : K, ∑ y : K, ∑ x : K, srDelta F (∑ i, l i * H i x y t)

theorem srNetLow (hd : Module.finrank F K=2) (H : Fin 3 → K → K → K → F) (hn : ∀ x y t, (∀ i, H i x y t=0) ↔ x=0 ∧ y=0 ∧ t=0) (s : Fin 3 → F) (hs : s ≠ 0) (hhi : -(q^3)*(q-1) < srNetScore F K H s) : ∃ l : Fin 3 → F, l ≠ 0 ∧ srNetScore F K H l < -(q^3)*(q-1) := by
  classical
  have hK : Fintype.card K=Fintype.card F^2 := by rw [Module.card_eq_pow_finrank (K:=F),hd]
  have hL : Fintype.card (Fin 3 → F)=Fintype.card F^3 := Fintype.card_pi_const F 3
  have ortho (v : Fin 3 → F) : (∑ l : Fin 3 → F, srDelta F (∑ i, l i*v i)) = if (∀ i,v i=0) then q^3*(q-1) else 0 := by
    split_ifs with h
    · simp [h,srDelta,hL]; ring
    · obtain ⟨i,hi⟩ := not_forall.mp h
      let f : (Fin 3 → F) →+ F := { toFun := fun l => ∑ j, l j*v j, map_zero' := by change ∑ j, (0:F)*v j=0; simp, map_add' := by intro x y; change ∑ j, (x j + y j)*v j=_; simp [add_mul,Finset.sum_add_distrib] }
      have sur : Function.Surjective f := by intro c; refine ⟨Pi.single i (c/v i),?_⟩; change ∑ j, (Pi.single i (c/v i) : Fin 3 → F) j * v j=c; simp [Pi.single_apply,ite_mul,div_mul_cancel₀ _ hi]
      have he := Nat.card_congr (AddMonoidHom.fiberEquivKerOfSurjective sur (0:F))
      have hk := AddSubgroup.card_ker_mul_card_of_surjective sur
      have hc : (Finset.univ.filter fun l : Fin 3 → F => f l=0).card * Fintype.card F = Fintype.card (Fin 3 → F) := by
        rw [←Fintype.card_subtype,←Nat.card_eq_fintype_card,←Nat.card_eq_fintype_card,←Nat.card_eq_fintype_card]; exact he ▸ hk
      change ∑ l : Fin 3 → F, srDelta F (f l)=0
      simp only [srDelta,Finset.sum_sub_distrib,Finset.sum_ite,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,mul_one,mul_zero,add_zero]; exact sub_eq_zero.mpr (by exact_mod_cast hc)
  have total : ∑ l, srNetScore F K H l=q^3*(q-1) := by
    unfold srNetScore
    rw [Finset.sum_comm]; apply Eq.trans (Finset.sum_congr rfl fun t _ => Finset.sum_comm.trans (Finset.sum_congr rfl fun y _ => Finset.sum_comm))
    simp_rw [ortho,hn]; have hite (x y t : K) (z : ℤ) : (if x=0 ∧ y=0 ∧ t=0 then z else 0) = if x=0 then (if y=0 then (if t=0 then z else 0) else 0) else 0 := by split_ifs <;> tauto
    simp_rw [hite]; simp
  let b : (Fin 3 → F) → ℤ := fun l => (if l=0 then q^6*(q-1)+q^3*(q-1) else 0) - q^3*(q-1)
  have z : srNetScore F K H 0 = q^6*(q-1) := by simp [srNetScore,srDelta,hK]; ring
  have sumB : ∑ l, b l=q^3*(q-1) := by simp [b,Finset.sum_sub_distrib,hL]; ring
  by_contra! h
  have Hlt := Finset.sum_lt_sum (s:=Finset.univ) (f:=b) (g:=srNetScore F K H) (fun l _ => by by_cases hl : l=0 <;> simp_all [b]) ⟨s,Finset.mem_univ _,by simpa [b,hs] using hhi⟩
  omega
