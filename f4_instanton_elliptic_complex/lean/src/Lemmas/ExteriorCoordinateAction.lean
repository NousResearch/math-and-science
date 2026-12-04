import Lemmas.OrbitModel
namespace F4InstantonComplex
noncomputable section
abbrev XP (k : ℕ) := ↥(⋀[ℝ]^k V)
abbrev VB := EuclideanSpace.basisFun (Fin 26) ℝ
def incEmb (k : ℕ) : IncTuple k ≃ (Fin k ↪o Fin 26) where
  toFun t := OrderEmbedding.ofStrictMono t.val t.property
  invFun t := ⟨t,t.strictMono⟩
  left_inv _ := rfl
  right_inv _ := by ext; rfl
def incSet (k : ℕ) := (incEmb k).trans Set.powersetCard.ofFinEmbEquiv
def xb (k : ℕ) (b : OrthonormalBasis (Fin 26) ℝ V) : OrthonormalBasis (IncTuple k) ℝ (XP k) :=
  (b.exteriorPower k).reindex (incSet k).symm
theorem xb_tuple (k : ℕ) (b : OrthonormalBasis (Fin 26) ℝ V) (t : IncTuple k) : xb k b t = exteriorPower.ιMulti ℝ k (b ∘ t.val) := by
  rw [xb, OrthonormalBasis.reindex_apply, ← OrthonormalBasis.coe_toBasis, OrthonormalBasis.toBasis_exteriorPower, exteriorPower.basis_apply]
  change exteriorPower.ιMulti ℝ k (b ∘ ⇑(Set.powersetCard.ofFinEmbEquiv.symm (Set.powersetCard.ofFinEmbEquiv (incEmb k t)))) = _
  rw [Equiv.symm_apply_apply]; rfl

def xact (g : V ≃ₗᵢ[ℝ] V) (k : ℕ) := (xb k VB).equiv (xb k (VB.map g)) (Equiv.refl _)
theorem xact_map (g : V ≃ₗᵢ[ℝ] V) (k : ℕ) : (xact g k).toLinearEquiv.toLinearMap = exteriorPower.map k g.toLinearEquiv.toLinearMap := by
  apply (xb k VB).toBasis.ext
  intro t
  change (xact g k) (xb k VB t) = exteriorPower.map k _ (xb k VB t)
  rw [xact, OrthonormalBasis.equiv_apply_basis, xb_tuple, xb_tuple, exteriorPower.map_apply_ιMulti]
  rfl

def formAct (g : V ≃ₗᵢ[ℝ] V) (k : ℕ) : Form k ≃ₗᵢ[ℝ] Form k :=
  ((xb k VB).repr.symm.trans (xact g k)).trans (xb k VB).repr
def formAlt {k : ℕ} (w : Form k) : V [⋀^Fin k]→ₗ[ℝ] ℝ :=
  (innerₗ (XP k) ((xb k VB).repr.symm w)).compAlternatingMap (exteriorPower.ιMulti ℝ k)
theorem formAlt_coord {k : ℕ} (w : Form k) (t : IncTuple k) : formAlt w (eVec ∘ t.val) = w t := by
  have he : eVec = ⇑VB := by funext i; simp [VB, EuclideanSpace.basisFun_apply,eVec,EuclideanSpace.single]
  rw [he]
  change inner ℝ ((xb k VB).repr.symm w) (exteriorPower.ιMulti ℝ k (VB ∘ t.val)) = _
  rw [← xb_tuple,real_inner_comm, ← OrthonormalBasis.repr_apply_apply, LinearIsometryEquiv.apply_symm_apply]
theorem formAlt_act (g : V ≃ₗᵢ[ℝ] V) {k : ℕ} (w : Form k) (x : Fin k → V) : formAlt (formAct g k w) (g ∘ x) = formAlt w x := by
  change inner ℝ ((xb k VB).repr.symm ((xb k VB).repr ((xact g k) ((xb k VB).repr.symm w)))) (exteriorPower.ιMulti ℝ k (g ∘ x)) = _
  rw [LinearIsometryEquiv.symm_apply_apply]
  have he := DFunLike.congr_fun (xact_map g k) (exteriorPower.ιMulti ℝ k x)
  rw [exteriorPower.map_apply_ιMulti] at he
  change xact g k _ = exteriorPower.ιMulti ℝ k (g ∘ x) at he
  rw [← he, LinearIsometryEquiv.inner_map_map]; rfl
end
end F4InstantonComplex
