import Lemmas.TrAlt
namespace E7Spin12Sp1InstantonComplex
noncomputable section
def trIx (i : Fin 64) : Fin 32 := ⟨if i.val%2=0 then i.val/2 else 31-i.val/2, by split <;> omega⟩
abbrev trL (i : Fin 64) : Fin 64 := Fin.castAdd 32 (trIx i)
abbrev trH (i : Fin 64) : Fin 64 := Fin.natAdd 32 (trIx i)
def trE (i : Fin 64) : ℤ := if i.val%2=0 then 1 else paritySign (pop6 (smask i &&& 21))
def trD (i : Fin 64) : ℤ := paritySign (i.val%2)
def trCol (i : Fin 64) : CV := (trE i : ℂ) • (cb (trL i) + ((trD i : ℂ)*Complex.I) • cb (trH i))
private def trMap : CV →ₗ[ℂ] CV := cb.constr ℂ trCol
private theorem trMap_surj : Function.Surjective trMap := by
  apply LinearMap.range_eq_top.mp; apply top_unique; rw [←cb.span_eq]; apply Submodule.span_le.mpr
  rintro _ ⟨r,rfl⟩
  have cm (i : Fin 64) : cb (trL i) + ((trD i : ℂ)*Complex.I) • cb (trH i) ∈ trMap.range := by
    have hn : (trE i : ℂ) ≠ 0 := by unfold trE paritySign; split_ifs <;> norm_num
    apply (trMap.range.smul_mem_iff hn).mp
    exact ⟨cb i, Module.Basis.constr_basis cb ℂ trCol i⟩
  have cols (j : Fin 32) : cb (Fin.castAdd 32 j) + Complex.I • cb (Fin.natAdd 32 j) ∈ trMap.range ∧ cb (Fin.castAdd 32 j) + (-Complex.I) • cb (Fin.natAdd 32 j) ∈ trMap.range := by
    let p : Fin 64 := ⟨2*j.val,by omega⟩; let m : Fin 64 := ⟨2*(31-j.val)+1,by omega⟩
    have hp : trIx p = j := by apply Fin.ext; simp [trIx,p]
    have hm : trIx m = j := by apply Fin.ext; simp [trIx,m]; omega
    have hdp : trD p = 1 := by simp [trD,p,paritySign]
    have hdm : trD m = -1 := by simp [trD,m,paritySign,Nat.add_mod]
    constructor
    · simpa only [trL,trH,hp,hdp,Int.cast_one,one_mul] using cm p
    · simpa only [trL,trH,hm,hdm,Int.cast_neg,Int.cast_one,neg_one_mul] using cm m
  induction r using Fin.addCases (m:=32) (n:=32) with
  | left j =>
    have h := trMap.range.smul_mem (1/2:ℂ) (trMap.range.add_mem (cols j).1 (cols j).2)
    have he (u v : CV) : (1/2:ℂ) • ((u+Complex.I • v)+(u+(-Complex.I) • v)) = u := by module
    rwa [he] at h
  | right j =>
    have h := trMap.range.smul_mem (-Complex.I/2) (trMap.range.sub_mem (cols j).1 (cols j).2)
    have he (u v : CV) : (-Complex.I/2) • ((u+Complex.I • v)-(u+(-Complex.I) • v)) = v := by funext l; simp only [Pi.smul_apply,Pi.add_apply,Pi.sub_apply,smul_eq_mul]; ring_nf; simp [Complex.I_sq]
    rwa [he] at h
def splitE : CV ≃ₗ[ℂ] CV := LinearEquiv.ofBijective trMap ⟨LinearMap.injective_iff_surjective.mpr trMap_surj,trMap_surj⟩
theorem splitE_col (i : Fin 64) : splitE (cb i) = trCol i := Module.Basis.constr_basis cb ℂ trCol i
end
end E7Spin12Sp1InstantonComplex
