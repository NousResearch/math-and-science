import Lemmas.DiagonalListReflection
namespace F4InstantonComplex.FrameCert.Diag
private def indexOf (h : Fin 32) (i : Fin (gb h.val).length) : blockIx 2 h := by
  let p := (gb h.val).get i
  have hp := (gb_mem p h.val).mp ((gb h.val).get_mem i)
  let u := pairCodeEquiv.symm ⟨p,hp.1⟩
  exact ⟨u, (code_grade u).symm.trans hp.2⟩
private theorem indexCode (h : Fin 32) (i : Fin (gb h.val).length) : code (indexOf h i).val = (gb h.val).get i := rfl
private noncomputable def indexEquiv (h : Fin 32) : Fin (gb h.val).length ≃ blockIx 2 h := Equiv.ofBijective (indexOf h) ⟨by
  intro i j e
  apply (gb_nodup _).get_inj_iff.mp
  simpa only [← indexCode] using congrArg (fun p : blockIx 2 h => code p.val) e, by
  intro u
  have hu : code u.val ∈ gb h.val := (gb_mem _ _).mpr ⟨(pairCodeEquiv u.val).property,(code_grade _).trans u.property⟩
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp hu
  refine ⟨i,Subtype.ext (pairCodeEquiv.injective (Subtype.ext ?_))⟩
  exact hi⟩
private theorem tab {α β} (L : List α) (F : α → α → β) : (L.map fun p => L.map (F p)) = List.ofFn (fun i => List.ofFn (fun j => F (L.get i) (L.get j))) := by
  conv_lhs => rw [← List.ofFn_get L]; simp only [List.map_ofFn,Function.comp_def]
private theorem gridC (h : Fin 32) (k : Fin 7) : (table h.val).map (List.map (evalC k.val)) = grid ((sampleMat h k).submatrix (indexEquiv h) (indexEquiv h)) := by
  simp only [table,List.map_map,Function.comp_def]
  exact tab _ _
private theorem lens : ∀ h : Fin 32, (gb h.val).length=1 ∨ (gb h.val).length=10 ∨ (gb h.val).length=12 := by decide +kernel
private theorem recover {ι κ : Type*} [Fintype ι] [Fintype κ] (e : ι ≃ κ) (C : Matrix κ κ ℤ) (a b : ℤ) (z : Prop) [Decidable z] : let A := C.submatrix e e; (if z then A=0 else A*((a+b) • A-A*A)=(a*b) • A ∧ ((a+b) • A-A*A).trace=8*a*b) → (if z then C=0 else C*((a+b) • C-C*C)=(a*b) • C ∧ ((a+b) • C-C*C).trace=8*a*b) := by
  dsimp only
  have inj {U V : Matrix κ κ ℤ} (he : U.submatrix e e = V.submatrix e e) : U=V := by ext i j; simpa using congrFun (congrFun he (e.symm i)) (e.symm j)
  by_cases hz : z
  · simp only [hz,ite_true]; exact inj (V:=0)
  · simp only [hz,ite_false]; intro hh
    let Y := (a+b) • C - C*C
    have ey : (a+b) • C.submatrix e e - C.submatrix e e * C.submatrix e e = Y.submatrix e e := by rw [Matrix.submatrix_mul_equiv]; rfl
    rw [ey,Matrix.submatrix_mul_equiv] at hh
    exact ⟨inj (V:=(a*b) • C) hh.1, ((e.sum_comp fun i => Y i i).symm.trans hh.2)⟩
attribute [local irreducible] sampleMat indexEquiv
theorem sample_checks_sound (h : Fin 32) (k : Fin 7) (hc : checks h.val k.val (table h.val) = true) : sampleOK h k := by
  classical
  apply recover (indexEquiv h) (sampleMat h k) (sampleA h k) (sampleB h k) (h.val=0)
  unfold checks at hc
  dsimp only at hc
  rw [gridC] at hc
  by_cases z : h.val=0
  · simp only [z,ite_true] at hc ⊢; exact gzero _ hc
  · simp only [z,ite_false] at hc ⊢; exact fromChecks _ _ _ (lens h) hc
end F4InstantonComplex.FrameCert.Diag
