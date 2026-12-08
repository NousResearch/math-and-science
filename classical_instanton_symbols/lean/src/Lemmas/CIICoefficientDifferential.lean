import Lemmas.CIICoefficientInsert
import Lemmas.CIIWordDifferential
namespace CartanClassicalInstantonSymbols
open Bicolor
variable {q k : ℕ}
lemma ciiExterior_push (b : Bool) (e : CiiPos q) (w : ExteriorWords k (CiiBare q)) : exteriorMap (k+1) (CiiPos q) (ciiPush b e w) = Bicolor.insert b e (exteriorMap k (CiiPos q) w) := by
  obtain ⟨f,rfl⟩ := (signs k (CiiBare q)).mkQ_surjective w
  exact DFunLike.congr_fun (bicolor_insert_commutes (k := k) b e) f
private def cleared (s : Fin 2) (d : Fin 4) : Fin 4 := if s=0 then (if ciiOccupied d 1 then 2 else 0) else (if ciiOccupied d 0 then 1 else 0)
private lemma erase_state (s : Fin 2) (j : Fin q) (x : CiiWord q) : ciiStateOf ((ciiSupport x).erase (toLex (j,s))) = Function.update x j (cleared s (x j)) := by
  funext l
  by_cases h : l=j
  · subst l; simp only [Function.update_self,ciiStateOf,Finset.mem_erase,cii_mem_support]; generalize x j = d; fin_cases s <;> fin_cases d <;> simp [cleared,ciiOccupied]
  · have hn (r : Fin 2) : toLex (l,r) ≠ toLex (j,s) := fun H => h (congrArg (fun z : CiiPos q => (ofLex z).1) H)
    have he (r : Fin 2) : toLex (l,r) ∈ (ciiSupport x).erase (toLex (j,s)) ↔ ciiOccupied (x l) r := Finset.mem_erase.trans ((and_iff_right (hn r)).trans (cii_mem_support ..))
    rw [Function.update_of_ne h]; simp only [ciiStateOf,he]; generalize x l = d; fin_cases d <;> rfl
theorem cii_coeff_d {q k : ℕ} (j : Fin q) (w : Bicolor.ExteriorWords k (CiiBare q)) : (ciiCoefficientEquiv q (k+1) (k+1) (Bicolor.exteriorMap (k+1) (CiiPos q) (ciiWordD j w))).val = ciiKCD j (ciiCoefficientEquiv q k k (Bicolor.exteriorMap k (CiiPos q) w)).val := by
  funext n x
  let E := exteriorMap (k+1) (CiiPos q)
  let u : ExteriorWords (k+1) (CiiPos q) := ciiPush true (j,0) w
  let v : ExteriorWords (k+1) (CiiPos q) := ciiPush false (j,1) w
  let f := exteriorMap k (CiiPos q) w
  have hh : E (ciiWordD j w) = (2:ℂ)⁻¹ • (Bicolor.insert true (toLex (j,0)) f + Bicolor.insert false (toLex (j,1)) f) := (E.map_smul (2:ℂ)⁻¹ (u+v)).trans (congrArg ((2:ℂ)⁻¹ • ·) ((E.map_add u v).trans (congrArg₂ (· + ·) (ciiExterior_push true (toLex (j,0)) w) (ciiExterior_push false (toLex (j,1)) w))))
  change (ciiCoefficientEquiv q _ _ (E (ciiWordD j w))).val n x = ciiKCD j (ciiCoefficientEquiv q k k f).val n x
  rw [hh,map_smul,map_add]
  simp only [Submodule.coe_smul_of_tower,Submodule.coe_add,Pi.smul_apply,Pi.add_apply,smul_eq_mul,cii_coeff_insert]
  have hr (s : Fin 2) : ((ciiSupport x).filter (· < toLex (j,s))).card = _ := cii_earlier j s x
  simp only [cii_mem_support,hr,erase_state,ciiKCD,ciiKSign,Complex.ofReal_pow,Complex.ofReal_neg,Complex.ofReal_one]
  generalize he : x j = d
  fin_cases d <;> norm_num [ciiOccupied,cleared,ciiShiftCount,pow_succ] <;> ring
end CartanClassicalInstantonSymbols
