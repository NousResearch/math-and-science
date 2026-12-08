import Lemmas.SplitSparseRestrict
namespace F4Sp3Sp1InstantonComplex
noncomputable section
def pscale (c : Fin 14) : ℝ := if c.val < 8 then 1 else Real.sqrt 2
def pnorm (c : Fin 14) : ℤ := if c.val < 8 then 1 else 2
def realZ3 (g : Fin 21) (i j : Fin 28) : ℤ :=
  let a := sparseRestrict (fun r c => (sp3Lift20 g r c).1) (ix14 i) (ix14 j)
  let b := sparseRestrict (fun r c => (sp3Lift20 g r c).2) (ix14 i) (ix14 j)
  if i.val<14 ∧ j.val<14 then a else if i.val<14 ∧ !(j.val<14) then -b else if !(i.val<14) ∧ j.val<14 then b else a
def realZ1 (q : Fin 3) (i j : Fin 28) : ℤ :=
  let u := ix14 i; let v := ix14 j
  match q with
  | ⟨0,_⟩ => if u=v then if !(i.val<14) ∧ j.val<14 then pnorm u else if i.val<14 ∧ !(j.val<14) then -pnorm u else 0 else 0
  | ⟨1,_⟩ => let a := sparseRestrict quatJ20 u v; if i.val<14 ∧ j.val<14 then a else if !(i.val<14) ∧ !(j.val<14) then -a else 0
  | ⟨2,_⟩ => let a := sparseRestrict quatJ20 u v; if !(i.val<14) ∧ j.val<14 then a else if i.val<14 ∧ !(j.val<14) then a else 0
def realZ : Fin 24 → Fin 28 → Fin 28 → ℤ := Fin.append realZ3 realZ1
def realForms : Fin 24 → Form 2 := Fin.append sp3Form sp1Form
private lemma scaled_prim (a : Fin 20) (c : Fin 14) : pscale c * primBasis a c = (unprim a c : ℝ) := by
  have hn : Real.sqrt 2 ≠ 0 := by positivity
  by_cases h : c.val < 8
  · simp [pscale,primBasis,unprim,h]
  · simp [pscale,primBasis,unprim,h]; field_simp
private lemma scaled_bil (M : Fin 20 → Fin 20 → ℤ) (i j : Fin 14) : pscale i * pscale j * (∑ a, ∑ b, primBasis a i * (M a b : ℝ) * primBasis b j) = (restrict14 M i j : ℝ) := by
  simp only [restrict14,Int.cast_sum,Int.cast_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro b _
  rw [← scaled_prim,← scaled_prim]; ring
private lemma scale3 (g : Fin 21) (i j : Fin 28) : pscale (ix14 i) * pscale (ix14 j) * sp3Entry g i j = (realZ3 g i j : ℝ) := by
  have hre := scaled_bil (fun r c => (sp3Lift20 g r c).1) (ix14 i) (ix14 j)
  have him := scaled_bil (fun r c => (sp3Lift20 g r c).2) (ix14 i) (ix14 j)
  simp only [←sparseRestrict_spec,realZ3,sp3Entry,ix14] at *
  split_ifs <;> simp_all only [Int.cast_neg,mul_neg]
private lemma scale1 (q : Fin 3) (i j : Fin 28) : pscale (ix14 i) * pscale (ix14 j) * sp1Entry q i j = (realZ1 q i j : ℝ) := by
  have hnorm (c : Fin 14) : pscale c * pscale c = (pnorm c : ℝ) := by by_cases h : c.val<8 <;> simp [pscale,pnorm,h]
  have hj : pscale (ix14 i) * pscale (ix14 j) * quatJ14 (ix14 i) (ix14 j) = (sparseRestrict quatJ20 (ix14 i) (ix14 j) : ℝ) := by rw [←sparseRestrict_spec]; exact scaled_bil ..
  fin_cases q <;> dsimp only [realZ1,sp1Entry,ix14] at * <;> split_ifs <;> simp_all
theorem real_scaled_forms (g : Fin 24) (t : IncTuple 2) : pscale (ix14 (t.val 0)) * pscale (ix14 (t.val 1)) * realForms g t = (realZ g (t.val 0) (t.val 1) : ℝ) := by
  induction g using Fin.addCases (m:=21) (n:=3) with
  | left g => simpa [realForms,realZ,sp3Form] using scale3 g (t.val 0) (t.val 1)
  | right g => simpa [realForms,realZ,sp1Form] using scale1 g (t.val 0) (t.val 1)
end
end F4Sp3Sp1InstantonComplex
