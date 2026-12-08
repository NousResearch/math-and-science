import Lemmas.CIICoefficientAtoms
namespace CartanClassicalInstantonSymbols
open Bicolor
variable {q k : ℕ}
def ciiShiftCount (b : Bool) : ℤ := if b then 1 else 0
theorem cii_coeff_insert (b : Bool) (e : CiiPos q) (f : Model k (CiiPos q)) (n : ℤ) (x : CiiWord q) :
  (ciiCoefficientEquiv q (k+1) (k+1) (Bicolor.insert b e f)).val n x = if e ∈ ciiSupport x then (-1 : ℂ)^((ciiSupport x).filter (· < e)).card * (ciiCoefficientEquiv q k k f).val (n - ciiShiftCount b) (ciiStateOf ((ciiSupport x).erase e)) else 0 := by
  classical
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add,Submodule.coe_add,Pi.add_apply,hf,hg]; split_ifs <;> simp [mul_add]
  | single z c =>
    obtain ⟨a,t⟩ := z
    simp only [Bicolor.insert,Finsupp.linearCombination_single,map_smul,Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul,ciiCoeff_single,cii_support_state,normal_cons_sorted]
    have he : (((advance b a).val : ℤ) = n) ↔ ((a.val : ℤ) = n - ciiShiftCount b) := by cases b <;> simp [advance,ciiShiftCount] <;> omega
    by_cases h : e ∈ embSet t
    · have hne : embSet t ≠ (ciiSupport x).erase e := by rintro H; rw [H] at h; exact Finset.notMem_erase _ _ h
      simp [h,hne]
    · simp only [dite_eq_right h,map_smul,Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul,ciiCoeff_single,embSet_insEmb,he]
      by_cases hg : e ∈ ciiSupport x
      · have hi : Insert.insert e (embSet t) = ciiSupport x ↔ embSet t = (ciiSupport x).erase e := by
          constructor
          · intro H; rw [←H,Finset.erase_insert h]
          · intro H; rw [H,Finset.insert_erase hg]
        simp only [ite_eq_left hg,hi]
        split_ifs with ha
        · have hs : ((embSet t).filter (· < e)).card = ((ciiSupport x).filter (· < e)).card := by rw [←hi.mpr ha.2,Finset.filter_insert,ite_eq_right (lt_irrefl e)]
          rw [hs]; ring
        · ring
      · have hi : Insert.insert e (embSet t) ≠ ciiSupport x := by intro H; exact hg (H ▸ Finset.mem_insert_self e (embSet t))
        simp [hg,hi]
end CartanClassicalInstantonSymbols
