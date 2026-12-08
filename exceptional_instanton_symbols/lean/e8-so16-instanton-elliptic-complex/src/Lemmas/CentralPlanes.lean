import Lemmas.CentralOrigin
namespace E8So16InstantonComplex.Central
open private xor_bit bit_spec from Lemmas.QuarticXorRank
open private decode from Lemmas.XorCoordinates
open QuarticSparse
noncomputable section
abbrev Centered (t : IncTuple 4) := quarticKeep false W t
lemma xcomm (a b : A) : xorIdx a b = xorIdx b a := by simp only [xorIdx,Nat.xor_comm]
lemma xself (a : A) : xorIdx a a = 0 := by simp [xorIdx,unmask]
lemma xzero (a : A) : xorIdx a 0 = a := by rw [xorIdx,show splitMask 0 = 0 by decide +kernel,Nat.zero_xor,decode]
lemma finishPlane (t : Origin) (h : Centered t.val) : xorIdx (t.val.val 1) (t.val.val 2) = t.val.val 3 := by
  have hbits (i : Fin 8) : bit (xorIdx (t.val.val 1) (t.val.val 2)) i = bit (t.val.val 3) i := by
    simp only [bit_eq,xor_bit]; have ht := h.2 i
    change (∑ j, qbit (t.val.val j) i) = 2 at ht
    rw [Fin.sum_univ_four,t.property,show qbit 0 i = 0 from (by decide +kernel : ∀ i, bit 0 i = 0) i] at ht
    have hb (a : A) : qbit a i < 2 := Nat.mod_lt _ (by decide)
    have h1 := hb (t.val.val 2); have h2 := hb (t.val.val 3)
    have e : qbit (t.val.val 1) i = if (splitMask (t.val.val 1)).testBit i.val then 1 else 0 := bit_spec _ _
    rw [e] at ht; split_ifs at * <;> omega
  have z := congrArg pack (funext hbits); rw [pack_bits,pack_bits] at z; exact (decode _).symm.trans ((congrArg unmask z).trans (decode _))
def sh : Fin 4 → Equiv.Perm (Fin 4) := ![1,Equiv.swap 0 1 * Equiv.swap 2 3,Equiv.swap 0 2 * Equiv.swap 1 3,Equiv.swap 0 3 * Equiv.swap 1 2]
lemma sign_sh (i : Fin 4) : Equiv.Perm.sign (sh i) = 1 := by fin_cases i <;> simp [sh]
lemma shift_plane (t : Origin) (h : Centered t.val) (i j : Fin 4) : xorIdx (t.val.val i) (t.val.val j) = t.val.val (sh i j) := by
  have e := finishPlane t h
  have f : xorIdx (t.val.val 1) (t.val.val 3) = t.val.val 2 := by rw [← e,xorIdx_twice]
  have g : xorIdx (t.val.val 2) (t.val.val 3) = t.val.val 1 := by rw [←e,xcomm (t.val.val 1) (t.val.val 2),xorIdx_twice]
  have a (k : A) : xorIdx (t.val.val 0) k = k := by rw [t.property,xcomm,xzero]
  have b (k : A) : xorIdx k (t.val.val 0) = k := by rw [t.property,xzero]
  fin_cases i <;> fin_cases j <;> first | exact e | exact f | exact g | exact (xcomm _ _).trans e | exact (xcomm _ _).trans f | exact (xcomm _ _).trans g | exact (xself _).trans t.property.symm | exact a _ | exact b _
lemma plane_act (t : Origin) (h : Centered t.val) (i : Fin 4) (u : Space) : T (t.val.val i) u t.val = u t.val := by
  let f := (altCoords 4).symm u
  change altCoords 4 (f.compLinearMap _) t.val = _
  rw [altCoords_eval,AlternatingMap.compLinearMap_apply]
  have e : (fun j => xorChange (t.val.val i) ((csBasis ∘ t.val.val) j)) = (csBasis ∘ t.val.val) ∘ sh i := by funext j; exact (xorChange_basis _ _).trans (congrArg csBasis (shift_plane t h i j))
  change f (fun j => xorChange (t.val.val i) ((csBasis ∘ t.val.val) j)) = _
  rw [e,f.map_perm,sign_sh,one_smul]; exact ((altCoords_eval 4 f _).symm.trans (congrFun ((altCoords 4).apply_symm_apply u) _))
def OnOrigin (u : Space) := ∀ t : IncTuple 4, t.val 0 ≠ 0 → u t = 0
lemma away (u : Space) (hu : OnOrigin u) (m : A) (t : IncTuple 4) (hm : m ∉ Set.range t.val) : T m u t = 0 := by
  obtain ⟨z,hz⟩ := trval m t; rw [hz,hu,mul_zero]
  intro he; apply hm; let σ := Tuple.sort ((xorPerm m) ∘ t.val)
  change xorIdx m (t.val (σ 0)) = 0 at he
  refine ⟨σ 0,(xorIdx_twice m _).symm.trans ((congrArg (xorIdx m) he).trans (xzero _))⟩
lemma anchored_avg (c : A) (u : Space) (hu : OnOrigin u) (t : Origin) (ht : Centered t.val) : P c u t.val = (128:ℂ)⁻¹ * (∑ i, ch c (t.val.val i)) * u t.val := by
  rw [P_apply]; simp only [Pi.smul_apply,smul_eq_mul,Finset.sum_apply]; rw [mul_assoc]; congr 1
  let S := Finset.univ.image t.val.val
  calc
    _ = ∑ m ∈ S, ch c m * T m u t.val := (Finset.sum_subset (Finset.subset_univ _) (by intro m _ hn; rw [away u hu m t.val (by simpa [S] using hn),mul_zero])).symm
    _ = _ := by rw [Finset.sum_image (fun _ _ _ _ h => t.val.property.injective h),Finset.sum_mul]; simp only [plane_act t ht]
end
end E8So16InstantonComplex.Central
