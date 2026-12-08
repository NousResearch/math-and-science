import Lemmas.TrAlt
namespace E7Su8InstantonComplex
noncomputable section
def trIx (i : Fin 70) : Fin 35 := ⟨i.val%35,by omega⟩
abbrev trL (i : Fin 70) := Fin.castAdd 35 (trIx i)
abbrev trH (i : Fin 70) := Fin.natAdd 35 (trIx i)
def trE (i : Fin 70) : ℤ := if i.val<35 then 1 else wedge4Sign (subsetOf (trIx i)) (compList (subsetOf (trIx i)))
def trD (i : Fin 70) : ℤ := if i.val<35 then -1 else 1
def trCol (i : Fin 70) : TrCV := (trE i : ℂ) • (trCB (trL i) + ((trD i : ℂ)*Complex.I) • trCB (trH i))
private def trMap : TrCV →ₗ[ℂ] TrCV := trCB.constr ℂ trCol
private theorem trMap_surj : Function.Surjective trMap := by
  apply LinearMap.range_eq_top.mp; apply top_unique; rw [←trCB.span_eq]; apply Submodule.span_le.mpr
  rintro _ ⟨r,rfl⟩
  have cm (i : Fin 70) : trCB (trL i) + ((trD i : ℂ)*Complex.I) • trCB (trH i) ∈ trMap.range := by
    have hs (s t : List ℕ) : wedge4Sign s t = 1 ∨ wedge4Sign s t = -1 := by unfold wedge4Sign; dsimp only; split <;> simp
    have hn : (trE i : ℂ) ≠ 0 := by
      unfold trE; split
      · norm_num
      · rcases hs (subsetOf (trIx i)) (compList (subsetOf (trIx i))) with h|h <;> rw [h] <;> norm_num
    apply (trMap.range.smul_mem_iff hn).mp
    exact ⟨trCB i, Module.Basis.constr_basis trCB ℂ trCol i⟩
  have cols (j : Fin 35) : trCB (Fin.castAdd 35 j) + Complex.I • trCB (Fin.natAdd 35 j) ∈ trMap.range ∧ trCB (Fin.castAdd 35 j) + (-Complex.I) • trCB (Fin.natAdd 35 j) ∈ trMap.range := by
    let p : Fin 70 := Fin.natAdd 35 j; let m : Fin 70 := Fin.castAdd 35 j
    have hp : trIx p = j := by apply Fin.ext; change (35+j.val)%35=j.val; omega
    have hm : trIx m = j := by apply Fin.ext; change j.val%35=j.val; omega
    have hdp : trD p = 1 := ite_eq_right (by change ¬35+j.val<35; omega)
    have hdm : trD m = -1 := ite_eq_left j.isLt
    constructor
    · simpa only [trL,trH,hp,hdp,Int.cast_one,one_mul] using cm p
    · simpa only [trL,trH,hm,hdm,Int.cast_neg,Int.cast_one,neg_one_mul] using cm m
  induction r using Fin.addCases (m:=35) (n:=35) with
  | left j =>
    have h := trMap.range.smul_mem (1/2:ℂ) (trMap.range.add_mem (cols j).1 (cols j).2)
    have he (u v : TrCV) : (1/2:ℂ) • ((u+Complex.I • v)+(u+(-Complex.I) • v)) = u := by module
    rwa [he] at h
  | right j =>
    have h := trMap.range.smul_mem (-Complex.I/2) (trMap.range.sub_mem (cols j).1 (cols j).2)
    have he (u v : TrCV) : (-Complex.I/2) • ((u+Complex.I • v)-(u+(-Complex.I) • v)) = v := by funext l; simp only [Pi.smul_apply,Pi.add_apply,Pi.sub_apply,smul_eq_mul]; ring_nf; simp [Complex.I_sq]
    rwa [he] at h
def trSplitE : TrCV ≃ₗ[ℂ] TrCV := LinearEquiv.ofBijective trMap ⟨LinearMap.injective_iff_surjective.mpr trMap_surj,trMap_surj⟩
theorem trSplitE_col (i : Fin 70) : trSplitE (trCB i) = trCol i := Module.Basis.constr_basis trCB ℂ trCol i
end
end E7Su8InstantonComplex
