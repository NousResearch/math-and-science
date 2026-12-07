import Lemmas.ChartBracket
import Lemmas.BlockFrameBasis
import Lemmas.BlockNormChart

noncomputable section

theorem srBracketRow {F K : Type} [Field F] [Fintype F] [Field K] [Fintype K] [Algebra F K] (hd : Module.finrank F K=2) (ht : 4 ≤ Fintype.card F) (U : Fin (Fintype.card F) → Submodule F (Fin 4 → K)) (h : SRWeights F K U) (i : Fin (Fintype.card F)) : let x := fun i => (srBlockBasis U h i 0 : Fin 4 → K); let y := fun i => (srBlockBasis U h i 1 : Fin 4 → K); let I := {j // j ≠ i}; ∃ (e : I ≃ Fˣ) (z:K) (c X Y : I → K), z≠0 ∧ (∀ j : I, srBracket x y i j≠0) ∧ (∀ j, algebraMap F K (e j:F) = (c j)^(Fintype.card F+1)) ∧ ∀ j : I, z*srBracket x y i j = c j*(X j*Y j^(Fintype.card F)-Y j*X j^(Fintype.card F)) := by
  classical
  let x (i) := (srBlockBasis U h i 0 : Fin 4 → K)
  let y (i) := (srBlockBasis U h i 1 : Fin 4 → K)
  let I := {j // j ≠ i}
  obtain ⟨j,hji⟩ := Fintype.exists_ne_of_one_lt_card (α:=Fin (Fintype.card F)) (by simp; omega) i
  obtain ⟨D,e,c,ker,sur,_,graph,norm,_⟩ := srBlockNormChart F K hd U h hji.symm
  obtain ⟨B,hB⟩ := srBlockFrameBasis U h i j hji.symm
  have b0 : B 0=x i := congrFun hB 0
  have b1 : B 1=y i := congrFun hB 1
  have vanish (w : U i) : D w=0 := by apply LinearMap.mem_ker.mp; rw [ker]; exact Submodule.subset_span w.property
  obtain ⟨z,nz,hz⟩ := srChartBracket B D sur (b0 ▸ vanish (srBlockBasis U h i 0)) (b1 ▸ vanish (srBlockBasis U h i 1))
  let X (s:I) := (D (x s)).1
  let Y (s:I) := (D (y s)).1
  refine ⟨e,z,c,X,Y,nz,?_,norm,?_⟩
  · intro s; obtain ⟨A,hA⟩ := srBlockFrameBasis U h i s s.property.symm
    have hn := ((Pi.basisFun K (Fin 4)).isUnit_det A).ne_zero
    rw [hA] at hn; exact hn
  · intro s; have H := hz (x s) (y s); rw [b0,b1] at H
    change z*srBracket x y i s = _ at H
    have hX : (D (x s)).2=c s*(X s)^(Fintype.card F) := graph s (srBlockBasis U h s 0)
    have hY : (D (y s)).2=c s*(Y s)^(Fintype.card F) := graph s (srBlockBasis U h s 1)
    rw [H,hX,hY]; dsimp [X,Y]; ring
