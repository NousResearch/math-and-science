import Lemmas.CIIPairEncoding
namespace CartanClassicalInstantonSymbols
open Bicolor
noncomputable def ciiHomSpace (q m r : ℕ) : Submodule ℂ (CiiKCArray q) where
  carrier := {f | ciiKCHom m r f}
  zero_mem' := by intro n x _; rfl
  add_mem' := by intro f g hf hg n x h; change f n x + g n x = 0; rw [hf n x h,hg n x h,add_zero]
  smul_mem' := by intro t f hf n x h; change t * f n x = 0; rw [hf n x h,mul_zero]
abbrev CiiKey (q m r : ℕ) := Fin (m+1) × (Fin r ↪o CiiPos q)
noncomputable def ciiRead (q m r : ℕ) : ciiHomSpace q m r →ₗ[ℂ] (CiiKey q m r → ℂ) where
  toFun f z := f.val (z.1.val : ℤ) ((ciiTupleWord q r z.2).val)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
theorem cii_read_bijective (q m r : ℕ) : Function.Bijective (ciiRead q m r) := by
  constructor
  · intro f g h; apply Subtype.ext; funext n x
    by_cases hn : 0 ≤ n ∧ n ≤ m
    · by_cases hx : ciiDegree x = r
      · let a : Fin (m+1) := ⟨n.toNat,by omega⟩
        let t := (ciiTupleWord q r).symm ⟨x,hx⟩
        have e := congrFun h (a,t); simpa [ciiRead,a,t,Int.toNat_of_nonneg hn.1] using e
      · rw [f.property n x (by omega),g.property n x (by omega)]
    · rw [f.property n x (by omega),g.property n x (by omega)]
  · intro v
    let f (n : ℤ) (x : CiiWord q) := if h : (0 ≤ n ∧ n ≤ m) ∧ ciiDegree x = r then v (⟨n.toNat,by omega⟩,(ciiTupleWord q r).symm ⟨x,h.2⟩) else 0
    have H : ciiKCHom m r f := by intro n x h; apply dif_neg; omega
    refine ⟨⟨f,H⟩,?_⟩; funext ⟨a,t⟩; simp [ciiRead,f,(ciiTupleWord q r t).property,show (a.val : ℤ) ≤ m by omega]
noncomputable def ciiCoefficientEquiv (q m r : ℕ) : (CiiKey q m r →₀ ℂ) ≃ₗ[ℂ] ciiHomSpace q m r := (Finsupp.linearEquivFunOnFinite ℂ ℂ _).trans (LinearEquiv.ofBijective _ (cii_read_bijective q m r)).symm
end CartanClassicalInstantonSymbols
