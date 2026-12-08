import Lemmas.SplitXorSupport
namespace Spin10InstantonComplex
noncomputable section
theorem matrix_rank_sum_fibers {I J Q : Type} [Fintype I] [Fintype J] [Fintype Q] [DecidableEq Q] (A : Matrix I J ℂ) (u : I → Q) (v : J → Q) (H : ∀ i j, A i j ≠ 0 → u i = v j) : A.rank = ∑ q, (A.submatrix (fun i : {i // u i = q} => i.1) (fun j : {j // v j = q} => j.1)).rank := by
  classical
  let B (q : Q) := A.submatrix (fun i : {i // u i = q} => i.1) (fun j : {j // v j = q} => j.1)
  have he (q : Q) (x : J → ℂ) (i : {i // u i = q}) : (B q).mulVecLin (fun j => x j.1) i = A.mulVecLin x i.1 := by
    change (∑ j : {j // v j = q}, A i.1 j.1 * x j.1) = ∑ j : J, A i.1 j * x j
    let s := Finset.univ.filter (fun j => v j = q)
    rw [← Finset.sum_subtype s (by simp [s]) (fun j => A i.1 j * x j)]
    apply Finset.sum_filter_of_ne
    intro j _ hz
    exact (H i j (left_ne_zero_of_mul hz)).symm.trans i.2
  let L : A.mulVecLin.range →ₗ[ℂ] ((q : Q) → (B q).mulVecLin.range) :=
    { toFun := fun y q => ⟨fun i => y.val i.val, by obtain ⟨x,hx⟩ := y.2; exact ⟨fun j => x j.val, funext (fun i => (he q x i).trans (congrFun hx i.val))⟩⟩
      map_add' := by intro y z; rfl
      map_smul' := by intro r y; rfl }
  have inj : Function.Injective L := by
    intro a b hab
    apply Subtype.ext; funext i
    exact congrFun (congrArg Subtype.val (congrFun hab (u i))) ⟨i,rfl⟩
  have sur : Function.Surjective L := by
    intro y; choose xs hx using fun q => (y q).2
    let x (j : J) := xs (v j) ⟨j,rfl⟩
    refine ⟨A.mulVecLin.rangeRestrict x, ?_⟩
    funext q; apply Subtype.ext; funext i
    change A.mulVecLin x i.val = (y q).val i
    rw [← he q x i, ← hx q]
    suffices (fun j : {j // v j = q} => x j.val) = xs q by rw [this]
    funext ⟨j,hj⟩; subst q; rfl
  exact ((LinearEquiv.ofBijective L ⟨inj,sur⟩).finrank_eq).trans (Module.finrank_pi_fintype ℂ)

def xorBlockZ (n : ℕ) (q : Fin 32) := (tailMatrixZ n).submatrix (fun i : {i : IncTuple (n+2) // rowXor i.val = q} => i.1) (fun j : {j : tailIdx n // colXor n j = q} => j.1)
theorem tailMatrix_rank_sum_xor (n : ℕ) : ((tailMatrixZ n).map (fun q : ℤ => (q : ℂ))).rank = ∑ q : Fin 32, ((xorBlockZ n q).map (fun z : ℤ => (z : ℂ))).rank := by
  let A := (tailMatrixZ n).map (fun z : ℤ => (z : ℂ))
  have H (t : IncTuple (n+2)) (g : tailIdx n) (hg : A t g ≠ 0) : rowXor t.val = colXor n g := by
    apply tailZ_xor_support n g t
    intro hz; exact hg (by change (tailZ n g t : ℂ) = 0; simp [hz])
  exact matrix_rank_sum_fibers A (fun t => rowXor t.val) (colXor n) H
end
end Spin10InstantonComplex
