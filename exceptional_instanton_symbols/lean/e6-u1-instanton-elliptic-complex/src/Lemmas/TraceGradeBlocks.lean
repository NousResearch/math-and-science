import Lemmas.TraceIntegerBridge
import Lemmas.WedgeGramSupport
namespace E6InstantonComplex.TraceGr
set_option maxRecDepth 8000
abbrev G := WGGrade
def grade (p : TFPos) := wgIndexGrade p.1 ^^^ wgIndexGrade p.2
abbrev Fiber (g : G) := {p : TFPos // grade p = g}
def block (g : G) : Matrix (Fiber g) (Fiber g) ℤ := tfZ.submatrix Subtype.val Subtype.val
def poly {A : Type*} [Ring A] (z : A) := z*z*z - ((100*256:ℤ) • (z*z) - (900*256^2:ℤ) • z)
private instance : Std.Associative (fun a b : G => a ^^^ b) := ⟨Fin.xor_assoc (show 64=2^6 by decide)⟩
private instance : Std.Commutative (fun a b : G => a ^^^ b) := ⟨Fin.xor_comm⟩
private lemma cancel (a b c : G) : (a ^^^ c) ^^^ (b ^^^ c) = a ^^^ b := by calc
  _ = (a ^^^ b) ^^^ (c ^^^ c) := by ac_rfl
  _ = _ := by rw [Fin.xor_self,Fin.xor_zero]
private lemma swap (a b c d : G) (h : a ^^^ d = c ^^^ b) : a ^^^ b = c ^^^ d := by
  calc
    _ = (a ^^^ d) ^^^ (b ^^^ d) := (cancel _ _ _).symm
    _ = (c ^^^ b) ^^^ (d ^^^ b) := by rw [h,Fin.xor_comm b d]
    _ = _ := cancel _ _ _
lemma invGrade : ∀ (i : TFLabel) (z : TFCoeff), z ∈ tfInvRow i → wgGenGrade z.1 = wgGenGrade i := by
  intro i z; rcases i with i|i
  · simp [tfInvRow]; rintro rfl; rfl
  · fin_cases i <;> simp [tfInvRow] <;> rintro (rfl | rfl | rfl | rfl) <;> decide
private lemma dualOff (k : TFLabel) (a b : TFIndex) (h : wgIndexGrade a ^^^ wgIndexGrade b ≠ wgGenGrade k) : tfAltDual k a b = 0 := by
  change ((tfInvRow k).map _).sum = 0; apply List.sum_eq_zero; intro z hz; obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hz
  have h0 : tfAlt c.1 a b = 0 := by by_contra ht; exact h ((wgSupport _ _ _ ht).trans (invGrade _ c hc))
  simp [h0]
private lemma crossOff (p q : TFPos) (h : grade p ≠ grade q) : tfCrossZ p.1 p.2 q.1 q.2 = 0 := by
  apply Finset.sum_eq_zero; intro k _
  by_cases ht : tfAlt k p.1 q.2 = 0
  · simp [ht]
  · rw [dualOff k q.1 p.2 (fun hc => h (swap _ _ _ _ ((wgSupport k _ _ ht).trans hc.symm))),mul_zero]
private lemma mateGrade : ∀ i : TFIndex, wgIndexGrade (tfMate i) = wgIndexGrade i ^^^ 32 := by decide +kernel
private lemma oneMate (a b : TFIndex) : grade (tfMate a,b) = grade (a,b) ^^^ 32 := by unfold grade; rw [mateGrade]; ac_rfl
private lemma twoMate (q : TFPos) : grade (tfJJ q) = grade q := by change wgIndexGrade (tfMate _) ^^^ wgIndexGrade (tfMate _) = _; rw [mateGrade,mateGrade,cancel]; rfl
private lemma baseOff (p q : TFPos) (h : grade p ≠ grade q) : tfBase p q = 0 := by
  have hh (r : TFPos) (hr : grade r = grade q) : tfDelta p r = 0 := if_neg (fun e => h ((congrArg grade (Prod.ext e.1 e.2)).trans hr))
  simp [tfBase,hh q rfl,hh _ (twoMate q)]
private lemma czOff (p q : TFPos) (h : grade p ≠ grade q) : tfCZ p q = 0 := by
  have hm : grade (tfMate p.1,p.2) ≠ grade (tfMate q.1,q.2) := by rw [oneMate,oneMate]; intro eq; have e := congrArg (· ^^^ (32:G)) eq; simp only [Fin.xor_assoc (show 64=2^6 by decide),Fin.xor_self,Fin.xor_zero] at e; exact h e
  simp [tfCZ,crossOff p q h,crossOff (tfMate p.1,p.2) (tfMate q.1,q.2) hm]
lemma off (p q : TFPos) (h : grade p ≠ grade q) : tfZ p q = 0 := by simp [tfZ,tfDZ,baseOff p q h,baseOff q p (Ne.symm h),czOff p q h,czOff q p (Ne.symm h)]
private lemma polyMap {A B : Type*} [Ring A] [Ring B] (f : A →+* B) (x : A) : poly (f x) = f (poly x) := by simp only [poly,map_mul,map_sub,map_zsmul]
attribute [local irreducible] tfZ grade
set_option maxHeartbeats 1000000 in
theorem ofBlocks (hb : ∀ g, poly (block g) = 0) : TFIntegerCubic := by
  classical
  let e := Equiv.sigmaFiberEquiv grade
  let R := Matrix.reindexRingEquiv ℤ e.symm
  let B := Matrix.blockDiagonal'RingHom Fiber ℤ
  have he : R tfZ = B block := by
    ext ⟨g,i⟩ ⟨h,j⟩; change tfZ i.val j.val = Matrix.blockDiagonal' block ⟨g,i⟩ ⟨h,j⟩
    by_cases gh : g=h
    · subst h; rw [Matrix.blockDiagonal'_apply_eq]; rfl
    · rw [Matrix.blockDiagonal'_apply_ne _ _ _ gh,off _ _]; simpa [i.property,j.property] using gh
  have hB : poly block = 0 := by funext g; exact hb g
  unfold TFIntegerCubic; apply sub_eq_zero.mp
  change poly tfZ = 0
  apply R.injective; change R.toRingHom (poly tfZ) = R.toRingHom 0; rw [←polyMap,map_zero]; change poly (R tfZ) = 0; rw [he,polyMap B,hB,map_zero]
end E6InstantonComplex.TraceGr
