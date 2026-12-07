import Mathlib

private theorem srTriDet {K : Type} [Field K] (B : Module.Basis (Fin 4) K (Fin 4 → K)) (x y : Fin 4 → K) : B.det ![B 0,B 1,x,y] = B.repr x 2*B.repr y 3-B.repr x 3*B.repr y 2 := by
  rw [Module.Basis.det_apply,Matrix.det_succ_column_zero,Fin.sum_univ_four]
  simp [Module.Basis.toMatrix_apply,Matrix.det_fin_three,Matrix.submatrix,Fin.succAbove,Fin.succ]; ring

theorem srChartBracket {K : Type} [Field K] (B : Module.Basis (Fin 4) K (Fin 4 → K)) (D : (Fin 4 → K) →ₗ[K] K × K) (sur : Function.Surjective D) (n0 : D (B 0)=0) (n1 : D (B 1)=0) : ∃ c : K, c≠0 ∧ ∀ x y, c*(Pi.basisFun K (Fin 4)).det ![B 0,B 1,x,y]=(D x).1*(D y).2-(D y).1*(D x).2 := by
  let d := (D (B 2)).1*(D (B 3)).2-(D (B 3)).1*(D (B 2)).2
  have exp (x : Fin 4 → K) : D x = (B.repr x 2) • D (B 2) + (B.repr x 3) • D (B 3) := by
    conv_lhs => rw [←B.sum_repr x,Fin.sum_univ_four]; simp [n0,n1]
  have wd (x y : Fin 4 → K) : (D x).1*(D y).2-(D y).1*(D x).2=d*B.det ![B 0,B 1,x,y] := by
    rw [exp x,exp y,srTriDet]; dsimp [d]; ring
  have nd : d≠0 := by
    obtain ⟨x,hx⟩ := sur (1,0); obtain ⟨y,hy⟩ := sur (0,1)
    intro e; have H := wd x y; simp [hx,hy,e] at H
  let E := Pi.basisFun K (Fin 4)
  have u : E.det B ≠ 0 := (E.isUnit_det B).ne_zero
  refine ⟨d/(E.det B), div_ne_zero nd u,fun x y => ?_⟩
  rw [wd]; have H := congrArg (fun f : (Fin 4 → K) [⋀^Fin 4]→ₗ[K] K => f ![B 0,B 1,x,y]) (AlternatingMap.eq_smul_basis_det B E.det)
  change E.det ![B 0,B 1,x,y] = E.det B * B.det ![B 0,B 1,x,y] at H
  change d/(E.det B)* E.det _= _; rw [H]; field_simp
