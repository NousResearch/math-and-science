import Lemmas.TrAlt
namespace E6Sp4InstantonComplex
noncomputable section
def trLo (i : Fin 42) : Fin 42 := if i.val<16 then ⟨i.val/2, by omega⟩ else if h : i.val<40 then ⟨16 + 4*((i.val-16)/4) + (i.val/2)%2, by omega⟩ else i
def trHi (i : Fin 42) : Fin 42 := if i.val<16 then ⟨15-i.val/2, by omega⟩ else if h : i.val<40 then ⟨16 + 4*((i.val-16)/4) + (3-(i.val/2)%2), by omega⟩ else i
def trSig (i : Fin 42) : ℤ := if i.val<16 then if i.val/2 ∈ [1,2,4,7] then -1 else 1 else if (i.val/2)%2=1 then -1 else 1
def trD (i : Fin 42) : ℤ := if 40 ≤ i.val then 0 else if i.val%2=1 then -trSig i else trSig i
def trExp (i : Fin 42) : ℕ := if i.val<40 then i.val%2 else 0
def trCoef (i : Fin 42) : ℂ := Complex.I^(trExp i) / (basisDenom i : ℂ)
def trCol (i : Fin 42) : CV := trCoef i • (trCB (trLo i) + (trD i : ℂ) • trCB (trHi i))
def trMap : CV →ₗ[ℂ] CV := trCB.constr ℂ trCol
theorem trCoef_ne_zero (i : Fin 42) : trCoef i ≠ 0 := by
  apply div_ne_zero (pow_ne_zero _ Complex.I_ne_zero)
  apply Complex.ofReal_ne_zero.mpr; unfold basisDenom; split_ifs <;> positivity
private theorem colMem (i : Fin 42) : trCB (trLo i) + (trD i : ℂ) • trCB (trHi i) ∈ trMap.range := by
  apply (trMap.range.smul_mem_iff (trCoef_ne_zero i)).mp
  exact ⟨trCB i,Module.Basis.constr_basis trCB ℂ trCol i⟩
private theorem covers : ∀ j : Fin 42, (∃ i : Fin 42, trLo i = j ∧ trD i = 0) ∨ ∃ a b : Fin 42, trLo a = trLo b ∧ trHi a = trHi b ∧ trD a = 1 ∧ trD b = -1 ∧ (trLo a = j ∨ trHi a = j) := by decide +kernel
private theorem trSurj : Function.Surjective trMap := by
  apply LinearMap.range_eq_top.mp; apply top_unique; rw [←trCB.span_eq]; apply Submodule.span_le.mpr
  rintro _ ⟨j,rfl⟩
  change trCB j ∈ trMap.range
  rcases covers j with ⟨i,rfl,hi⟩ | ⟨a,b,hl,hh,ha,hb,hj⟩
  · simpa [hi] using colMem i
  · have m := colMem a; have n := colMem b
    simp only [←hl,←hh,ha,hb,Int.cast_one,Int.cast_neg,one_smul,neg_one_smul] at m n
    rcases hj with rfl|rfl
    · have eqn (u v : CV) : (1/2:ℂ) • ((u+v)+(u+-v)) = u := by module
      simpa only [eqn] using trMap.range.smul_mem (1/2:ℂ) (trMap.range.add_mem m n)
    · have eqn (u v : CV) : (1/2:ℂ) • ((u+v)-(u+-v)) = v := by module
      simpa only [eqn] using trMap.range.smul_mem (1/2:ℂ) (trMap.range.sub_mem m n)
def trE : CV ≃ₗ[ℂ] CV := LinearEquiv.ofBijective trMap ⟨LinearMap.injective_iff_surjective.mpr trSurj,trSurj⟩
theorem trE_col (i : Fin 42) : trE (trCB i) = trCol i := Module.Basis.constr_basis trCB ℂ trCol i
end
end E6Sp4InstantonComplex
