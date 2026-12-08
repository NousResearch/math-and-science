import Lemmas.CIIActionImage
import Lemmas.UniversalCriterion
namespace CartanClassicalInstantonSymbols
open scoped Quaternion Matrix
open Matrix
variable {q : ℕ}
private noncomputable def atom (i : Fin q) (z : ℍ) := (rowPack (Fin q)).symm (Pi.single i z)
private lemma getAct (a : ℍ) (B : Matrix (Fin q) (Fin q) ℍ) (i j : Fin q) (z : ℍ) : rowPack _ (ciiAction a B (atom i z)) j = (if i=j then a*z else 0) - z*B i j := by
  simp [atom, ciiAction, Pi.single_apply, mul_ite, eq_comm]
private lemma atom_re (i j : Fin q) (z : ℍ) : atom i z (j,0) = if i=j then z.re else 0 := by
  simp [atom, rowPack, Pi.single_apply, apply_ite QuaternionAlgebra.re, eq_comm]
private lemma packE (j : Fin q) : rowPack _ (Pi.single (j,0) 1) = Pi.single j (1:ℍ) := by
  funext k; by_cases h : k=j
  · subst k; apply Quaternion.ext <;> simp [rowPack]
  · apply Quaternion.ext <;> simp [rowPack,h]
private noncomputable abbrev II : ℍ := ⟨0,1,0,0⟩
private noncomputable abbrev JJ : ℍ := ⟨0,0,1,0⟩
private theorem pure_central_zero (a b : ℍ) (ha : star a = -a) (h : ∀ z : ℍ, a*z - z*b = 0) : a = 0 := by
  have hab : a=b := sub_eq_zero.mp (by simpa using h 1)
  subst b
  have hr := congrArg QuaternionAlgebra.re ha
  have hi := congrArg QuaternionAlgebra.imK (h JJ)
  have hj := congrArg QuaternionAlgebra.imK (h II)
  have hk := congrArg QuaternionAlgebra.imJ (h II)
  apply Quaternion.ext <;> simp [II,JJ] at * <;> linarith
private theorem imaginary_axes (b : ℍ) (hI : ∃ t : ℝ, -(II*b) = t • (1:ℍ)) (hJ : ∃ t : ℝ, -(JJ*b) = t • (1:ℍ)) : b=0 := by
  obtain ⟨t,ht⟩ := hI; obtain ⟨s,hs⟩ := hJ
  have A := congrArg QuaternionAlgebra.imI ht
  have B := congrArg QuaternionAlgebra.imK hs
  have C := congrArg QuaternionAlgebra.imK ht
  have D := congrArg QuaternionAlgebra.imJ ht
  apply Quaternion.ext <;> simp [II,JJ] at * <;> linarith
theorem cii_canonical_one {q : ℕ} (hq : 1 < q) (j : Fin q) : ExactAt1 (K_CII1 q) (Pi.single (j,0) 1) := by
  classical
  let ξ : Fin q × Fin 4 → ℝ := Pi.single (j,0) 1
  intro ω hω
  obtain ⟨η,rfl⟩ := covec_surjective ω
  obtain ⟨a,B,ha,hB,h⟩ := (cii_mem_iff_action _).mp hω
  have ht (x : Fin q × Fin 4 → ℝ) : ciiAction a B x = (x (j,0)) • η - (dotProduct η x) • ξ := by
    funext s
    have he := h x (Pi.single s 1)
    simpa [ξ,wedge_pair_apply,smul_eq_mul,single_dotProduct,mul_comm] using he.symm
  have he (i k : Fin q) (z : ℍ) (hz : atom i z (j,0) = 0) : (if i=k then a*z else 0) - z*B i k = -(dotProduct η (atom i z)) • ((Pi.single j (1:ℍ) : Fin q → ℍ) k) := by
    have hh := congrArg (fun x => rowPack (Fin q) x k) (ht (atom i z))
    simpa [getAct,hz,ξ,packE,neg_smul] using hh
  obtain ⟨k,hk⟩ : ∃ k : Fin q, k ≠ j := by
    let k0 : Fin q := ⟨0,by omega⟩; let k1 : Fin q := ⟨1,by omega⟩
    by_cases h : k0 = j
    · exact ⟨k1,by rw [← h]; intro he; have := congrArg Fin.val he; simp [k0,k1] at this⟩
    · exact ⟨k0,h⟩
  have ha0 : a = 0 := pure_central_zero a (B k k) ha (fun z => by simpa [hk] using he k k z (by simp [atom_re,hk]))
  subst a
  have hbj (i : Fin q) : B i j = 0 := by
    apply imaginary_axes
    · refine ⟨-(dotProduct η (atom i II)), ?_⟩
      simpa using he i j II (by simp [II,atom_re])
    · refine ⟨-(dotProduct η (atom i JJ)), ?_⟩
      simpa using he i j JJ (by simp [JJ,atom_re])
  have hrow (i : Fin q) : B j i = 0 := by
    have H : star (B j i) = -B i j := congrFun (congrFun hB i) j
    simpa [hbj] using H
  have hact0 : ciiAction 0 B (atom j 1) = 0 := by
    apply (rowPack _).injective
    funext i; simp [getAct,hrow]
  have hv := ht (atom j 1)
  rw [hact0,atom_re] at hv
  have hη : η = dotProduct η (atom j 1) • ξ := by simpa [sub_eq_zero,eq_comm] using hv
  let r := dotProduct η (atom j 1)
  refine ⟨r,?_⟩
  change covec η = r • covec ξ
  change η = r • ξ at hη
  rw [hη]; ext v; simp [covec_apply,smul_dotProduct]
end CartanClassicalInstantonSymbols
