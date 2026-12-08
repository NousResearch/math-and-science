import Lemmas.WedgeGramClear
namespace E6InstantonComplex
set_option maxRecDepth 8000
abbrev WGGrade := Fin 64
def wgAlbertGrade (j : Fin 27) : WGGrade := if j.val < 3 then 0 else ⟨j.val+5,by omega⟩
def wgIndexGrade (i : Fin 54) : WGGrade := wgAlbertGrade (rcReal i) ^^^ (if rcHalf i then 32 else 0)
def wgGenGrade : TFLabel → WGGrade
  | .inl k => wgAlbertGrade (derivPick k).1 ^^^ wgAlbertGrade (derivPick k).2
  | .inr k => wgAlbertGrade k ^^^ 32
def wgGrade (u : WGLabel) := wgIndexGrade u.1 ^^^ wgGenGrade u.2
abbrev WGFiber (g : WGGrade) := {u : WGLabel // wgGrade u = g}
def wgBlock (g : WGGrade) : Matrix (WGFiber g) (WGFiber g) ℤ := wgMatrixInt.submatrix Subtype.val Subtype.val
def wgIP {A : Type*} [Ring A] (M : A) := M * (((6:ℤ) • M - ((5*3456:ℤ) • 1)) * ((27:ℤ) • M - ((29*3456:ℤ) • 1)) * ((3:ℤ) • M - ((5*3456:ℤ) • 1)))
private lemma ipMap {A B : Type*} [Ring A] [Ring B] (f : A →+* B) (x : A) : wgIP (f x) = f (wgIP x) := by simp only [wgIP,map_mul,map_sub,map_zsmul,map_one]
private lemma inverseRowGrade : ∀ (i : TFLabel) (z : TFCoeff), z ∈ tfInvRow i → wgGenGrade z.1 = wgGenGrade i := by
  intro i z; rcases i with i|i
  · simp [tfInvRow]; rintro rfl; rfl
  · fin_cases i <;> simp [tfInvRow] <;> rintro (rfl | rfl | rfl | rfl) <;> decide
lemma wgOff_of_support (hs : ∀ k a b, wgEntry k a b ≠ 0 → wgIndexGrade a ^^^ wgIndexGrade b = wgGenGrade k) (u v : WGLabel) (h : wgGrade u ≠ wgGrade v) : wgMatrixInt u v = 0 := by
  have huv : u ≠ v := fun e => h (congrArg wgGrade e)
  have hx (k : TFLabel) (hk : wgGenGrade k = wgGenGrade u.2) : wgCross u.1 v.1 v.2 k = 0 := by
    apply Finset.sum_eq_zero; intro r _
    by_cases h1 : wgEntry v.2 u.1 r = 0
    · simp [h1]
    by_cases h2 : wgEntry k v.1 r = 0
    · simp [h2]
    have h3 := (hs k v.1 r h2).trans hk
    have h4 := hs v.2 u.1 r h1
    have hxor (a b c d e : WGGrade) (h1 : a ^^^ e = d) (h2 : b ^^^ e = c) : a ^^^ c = b ^^^ d := by rw [←h1,←h2,←Fin.xor_assoc (show 64=2^6 by decide),Fin.xor_comm a b,Fin.xor_assoc (show 64=2^6 by decide)]
    exact (h (hxor _ _ _ _ _ h4 h3)).elim
  have hz : wgDualCross u.1 v.1 v.2 u.2 = 0 := by
    apply List.sum_eq_zero; intro x hmem; obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hmem; simp [hx c.1 (inverseRowGrade u.2 c hc)]
  simp [wgMatrixInt,huv,hz]
attribute [local irreducible] wgMatrixInt wgGrade
set_option maxHeartbeats 1000000 in
theorem wgInt_of_blocks (ho : ∀ u v, wgGrade u ≠ wgGrade v → wgMatrixInt u v = 0) (hb : ∀ g, wgIP (wgBlock g) = 0) : WGIntQuartic := by
  classical
  let e := Equiv.sigmaFiberEquiv wgGrade
  let R := Matrix.reindexRingEquiv ℤ e.symm
  let B := Matrix.blockDiagonal'RingHom WGFiber ℤ
  have he : R wgMatrixInt = B wgBlock := by
    ext ⟨g,i⟩ ⟨h,j⟩
    change wgMatrixInt i.val j.val = Matrix.blockDiagonal' wgBlock ⟨g,i⟩ ⟨h,j⟩
    by_cases gh : g=h
    · subst h; rw [Matrix.blockDiagonal'_apply_eq]; rfl
    · rw [Matrix.blockDiagonal'_apply_ne _ _ _ gh,ho _ _]; simpa [i.property,j.property] using gh
  have hB : wgIP wgBlock = 0 := by funext g; exact hb g
  change wgIP wgMatrixInt = 0
  apply R.injective
  change R.toRingHom (wgIP wgMatrixInt) = R.toRingHom 0
  rw [←ipMap,map_zero]; change wgIP (R wgMatrixInt) = 0
  rw [he,ipMap B,hB,map_zero]
end E6InstantonComplex
