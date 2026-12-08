import Lemmas.AlbertBilinearModel
namespace F4InstantonComplex
private def diagA (a b c : ℝ) : Albert := ⟨a,b,c,0,0,0⟩
private theorem diagonal_mul (a b c : ℝ) (Y : Albert) : jmul (diagA a b c) Y = ⟨a*Y.a,b*Y.b,c*Y.c,fun i => (1/2:ℝ)*((b+c)*Y.x i),fun i => (1/2:ℝ)*((c+a)*Y.y i),fun i => (1/2:ℝ)*((a+b)*Y.z i)⟩ := by simp [diagA,jmul,odot,omul,oconj]
private theorem diagonal_sq (a b c : ℝ) : jmul (diagA a b c) (diagA a b c) = diagA (a*a) (b*b) (c*c) := by rw [diagonal_mul]; simp [diagA]; rfl
private theorem diagonal_jordan (a b c : ℝ) (Y : Albert) : let X := diagA a b c; jmul (jmul (jmul X X) Y) X = jmul (jmul X X) (jmul Y X) := by
  dsimp only
  rw [diagonal_sq,product_comm _ (diagA a b c),product_comm Y (diagA a b c)]
  simp only [diagonal_mul,Albert.mk.injEq]
  refine ⟨by ring,by ring,by ring,?_,?_,?_⟩ <;> (funext i; ring)
private lemma da (s t : ℝ) : toAlbert (diagV s t) = diagA (s+t) (-s+t) (-2*t) := by
  have ce (i : Fin 26) : diagV s t i = (if i=0 then s else 0)+(if i=1 then Real.sqrt 3*t else 0) := by
    by_cases h : i=0 <;> by_cases k : i=1 <;> simp [diagV,eVec,h,k,Ne.symm,eq_comm] at *
  have z (i : Fin 26) (hi : 2 ≤ i.val) : diagV s t i = 0 := by
    have h : i ≠ 0 := by intro e; subst i; contradiction
    have k : i ≠ 1 := by intro e; subst i; contradiction
    simp [ce,h,k]
  have hs : Real.sqrt 3 ≠ 0 := by positivity
  unfold toAlbert diagA
  congr 1
  · simp [ce]
  · simp [ce]
  · simp [ce]; field_simp
  · funext i; exact z _ (by change 2 ≤ 2 + i.val; omega)
  · funext i; exact z _ (by change 2 ≤ 10 + i.val; omega)
  · funext i; exact z _ (by change 2 ≤ 18 + i.val; omega)
private lemma unit_DX (r : ℝ) : DX (r,0) = diagA r r r := by simp [DX,diagA,toAlbert]; rfl
private lemma unit_act (r : ℝ) (y : AC) : coordJordan (r,0) y = r • y := by
  apply traceCoordinates.symm.injective
  change DX (EX (jmul (DX (r,0)) (DX y))) = DX (r • y)
  rw [DX_EX,unit_DX,diagonal_mul]
  dsimp only [DX]; rw [Albert.mk.injEq]; refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals first | (funext i; dsimp [toAlbert]; ring) | (dsimp [toAlbert]; ring)
private lemma cmc (x y : AC) : coordJordan x y = coordJordan y x := congrArg EX (product_comm _ _)
private lemma scalar_shift (r : ℝ) (v y : AC) (hj : coordJordan v (coordJordan (coordJordan v v) y) = coordJordan (coordJordan v v) (coordJordan v y)) : let x : AC := (r,0)+v; coordJordan x (coordJordan (coordJordan x x) y) = coordJordan (coordJordan x x) (coordJordan x y) := by
  dsimp only
  have uv : coordJordan v (r,0) = r • v := (cmc _ _).trans (unit_act ..)
  have uu : coordJordan (r,0) (r,0) = (r*r,0) := by rw [unit_act]; exact Prod.ext rfl (smul_zero r)
  simp only [LinearMap.add_apply,map_add,uu,uv,unit_act,map_smul,LinearMap.smul_apply,smul_add,smul_smul]
  rw [hj]
  module
private lemma decmul (x y : AC) : DX (coordJordan x y) = jmul (DX x) (DX y) := DX_EX _
theorem jordan_of_diagonalization (hd : ∀ ξ : V, ∃ (s t : ℝ) (g : V ≃ₗᵢ[ℝ] V), AlbertAction g ∧ g ξ = diagV s t) (X Y : Albert) : jmul (jmul (jmul X X) Y) X = jmul (jmul X X) (jmul Y X) := by
  let r := (EX X).1
  let v := (EX X).2
  obtain ⟨s,t,g,⟨a,hv,hm,_,_,_⟩,he⟩ := hd v
  have jv : jmul (jmul (jmul (toAlbert v) (toAlbert v)) Y) (toAlbert v) = jmul (jmul (toAlbert v) (toAlbert v)) (jmul Y (toAlbert v)) := by
    apply a.injective
    simp only [hm,hv,he,da]
    exact diagonal_jordan _ _ _ _
  have hh : coordJordan (0,v) (coordJordan (coordJordan (0,v) (0,v)) (EX Y)) = coordJordan (coordJordan (0,v) (0,v)) (coordJordan (0,v) (EX Y)) := by
    apply traceCoordinates.symm.injective
    change DX _ = DX _
    simp only [decmul,DX_zero,DX_EX]
    rw [product_comm (toAlbert v) (jmul _ Y), product_comm (toAlbert v) Y]
    exact jv
  have hx : (r, (0:V)) + (0,v) = EX X := by apply Prod.ext <;> simp [r,v]
  have H := congrArg DX (scalar_shift r (0,v) (EX Y) hh)
  rw [hx] at H
  simp only [decmul,DX_EX] at H
  rw [product_comm _ X,product_comm Y X]
  exact H
end F4InstantonComplex
