import Lemmas.WedgeGramLookup
namespace E6InstantonComplex.WGPacked.Half
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
private def F (i : Fin 54) : Fin 54 := i+27
private lemma FF : ∀ i, F (F i) = i := by decide +kernel
private def flip : Fin 54 ≃ Fin 54 := ⟨F,F,FF,FF⟩
private def s (k : TFLabel) : ℤ := if (wgCode k).val ≥ 52 then -1 else 1
private lemma modF : ∀ i, (F i).val % 27 = i.val % 27 := by decide +kernel
private lemma topF : ∀ i, ((F i).val ≥ 27) ↔ ¬ (i.val ≥ 27) := by decide +kernel
private lemma gradesF : ∀ i r, wgIndexGrade (F i) ^^^ wgIndexGrade (F r) = wgIndexGrade i ^^^ wgIndexGrade r := by decide +kernel
private lemma wtF : ∀ i, tfWeight (F i) = tfWeight i := by decide +kernel
private lemma ss : ∀ k, s k * s k = 1 := by intro k; simp [s]; split <;> decide
private lemma entryF (k : TFLabel) (i r : Fin 54) : wgEntry k (F i) (F r) = s k * wgEntry k i r := by
  rw [← fast_eq,← fast_eq]; unfold fast; rw [gradesF,modF,modF]; unfold s
  by_cases hg : wgIndexGrade i ^^^ wgIndexGrade r = wgGenGrade k <;> by_cases ht : i.val ≥ 27 <;> by_cases hk : (wgCode k).val ≥ 52 <;> simp [hg, ht, hk, topF]
private lemma crossF (i j : Fin 54) (k l : TFLabel) : wgCross (F i) (F j) k l = (s k * s l) * wgCross i j k l := by
  unfold wgCross
  rw [← flip.sum_comp (fun r => tfWeight r * wgEntry k (F i) r * wgEntry l (F j) r), Finset.mul_sum]
  apply Finset.sum_congr rfl; intro r _; change tfWeight (F r) * wgEntry k (F i) (F r) * wgEntry l (F j) (F r) = _
  rw [wtF,entryF,entryF]; ring
private lemma invS : ∀ l, (tfInvRow l).all (fun c => s c.1 == s l) = true := by decide +kernel
private lemma dualF (i j : Fin 54) (k l : TFLabel) : wgDualCross (F i) (F j) k l = (s k * s l) * wgDualCross i j k l := by
  unfold wgDualCross; rw [← List.sum_map_mul_left]; apply congrArg List.sum; apply List.map_congr_left; intro c hc
  rw [crossF,beq_iff_eq.mp (List.all_eq_true.mp (invS l) c hc)]; ring
private def L (u : WGLabel) : WGLabel := (F u.1,u.2)
private lemma LL (u : WGLabel) : L (L u) = u := Prod.ext (FF u.1) rfl
private lemma L_inj : Function.Injective L := fun a b h => (LL a).symm.trans ((congrArg L h).trans (LL b))
private lemma matF (u v : WGLabel) : wgMatrixInt (L u) (L v) = s u.2 * wgMatrixInt u v * s v.2 := by
  change (if L u = L v then 3456 else 0) - tfWeight (F v.1) * wgDualCross (F u.1) (F v.1) v.2 u.2 = s u.2 * ((if u=v then 3456 else 0) - tfWeight v.1 * wgDualCross u.1 v.1 v.2 u.2) * s v.2
  rw [wtF,dualF]; by_cases h : u=v
  · subst v; simp only [ite_true]; have h := ss u.2; linear_combination (3456:ℤ)*(-h)
  · simp only [ite_eq_right_iff.mpr (fun e => (h e).elim),ite_eq_right_iff.mpr (fun e => (h (L_inj e)).elim)]; ring
private lemma gradeL : ∀ u, wgGrade (L u) = wgGrade u ^^^ 32 := by intro ⟨i,k⟩; revert i; cases k with | inl n => revert n; decide +kernel | inr n => revert n; decide +kernel
private lemma xx : ∀ g : WGGrade, (g ^^^ 32) ^^^ 32 = g := by decide +kernel
private def eF (g : WGGrade) : WGFiber (g ^^^ 32) ≃ WGFiber g where
  toFun u := ⟨L u.1,by rw [gradeL,u.2,xx]⟩
  invFun u := ⟨L u.1,by rw [gradeL,u.2]⟩
  left_inv u := Subtype.ext (LL u.1)
  right_inv u := Subtype.ext (LL u.1)
private def innerHom {R : Type*} [Ring R] (d : R) (hd : d*d = 1) : R →+* R where
  toFun x := d*x*d
  map_one' := by simpa using hd
  map_zero' := by simp
  map_add' x y := by simp [mul_add,add_mul]
  map_mul' x y := by calc
    d*(x*y)*d = d*x*(d*d)*y*d := by rw [hd]; simp [mul_assoc]
    _ = d*x*d*(d*y*d) := by simp only [mul_assoc]
private theorem ipMap {R S : Type*} [Ring R] [Ring S] (f : R →+* S) (x : R) : wgIP (f x) = f (wgIP x) := by simp only [wgIP,map_mul,map_sub,map_zsmul,map_one]
attribute [local irreducible] wgIP wgGrade wgMatrixInt
theorem transport (g : WGGrade) (h : wgIP (wgBlock g) = 0) : wgIP (wgBlock (g ^^^ 32)) = 0 := by
  let E := Matrix.reindexRingEquiv ℤ (eF g)
  let sig (i : WGFiber g) := s i.1.2
  let d := Matrix.diagonal sig
  have hd : d*d = 1 := by change Matrix.diagonal sig * Matrix.diagonal sig = _; rw [Matrix.diagonal_mul_diagonal]; simpa only [sig,ss] using (Matrix.diagonal_one (n:=WGFiber g) (α:=ℤ))
  let C := innerHom d hd
  have eqm : E (wgBlock (g ^^^ 32)) = C (wgBlock g) := by
    ext i j; change wgMatrixInt (L i.1) (L j.1) = ((Matrix.diagonal sig * wgBlock g) * Matrix.diagonal sig) i j
    rw [Matrix.mul_diagonal,Matrix.diagonal_mul]; exact matF _ _
  apply E.injective
  change E.toRingHom (wgIP (wgBlock (g ^^^ 32))) = E.toRingHom 0
  rw [← ipMap, map_zero]; change wgIP (E (wgBlock (g ^^^ 32))) = 0
  rw [eqm,ipMap,h,map_zero]
end E6InstantonComplex.WGPacked.Half
