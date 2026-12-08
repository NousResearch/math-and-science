import Lemmas.SplitModel
namespace E8So16InstantonComplex
noncomputable section
open Module LinearMap
variable {ι : Type}
abbrev RealTuple (ι : Type) := EuclideanSpace ℝ ι
def castTuple : RealTuple ι →ₗ[ℝ] (ι → ℂ) := (Complex.ofRealLI.toLinearMap.compLeft ι).comp (EuclideanSpace.equiv ι ℝ).toLinearMap
def reTuple : (ι → ℂ) →ₗ[ℝ] RealTuple ι := (EuclideanSpace.equiv ι ℝ).symm.toLinearMap.comp (Complex.reLm.compLeft ι)
def imTuple : (ι → ℂ) →ₗ[ℝ] RealTuple ι := (EuclideanSpace.equiv ι ℝ).symm.toLinearMap.comp (Complex.imLm.compLeft ι)
lemma tuple_re_im (z : ι → ℂ) : castTuple (reTuple z) + Complex.I • castTuple (imTuple z) = z := by
  funext i; exact (mul_comm Complex.I _ ▸ Complex.re_add_im (z i) : _)
def extSpace (A : Submodule ℝ (RealTuple ι)) : Submodule ℂ (ι → ℂ) where
  carrier := {z | reTuple z ∈ A ∧ imTuple z ∈ A}
  zero_mem' := by simp
  add_mem' := by rintro x y ⟨hx,hx'⟩ ⟨hy,hy'⟩; exact ⟨map_add reTuple x y ▸ A.add_mem hx hy, map_add imTuple x y ▸ A.add_mem hx' hy'⟩
  smul_mem' := by
    rintro a z ⟨hr,hi⟩
    have h1 : reTuple (a • z) = a.re • reTuple z - a.im • imTuple z := by ext i; exact Complex.mul_re _ _
    have h2 : imTuple (a • z) = a.re • imTuple z + a.im • reTuple z := by ext i; exact Complex.mul_im _ _
    exact ⟨h1 ▸ A.sub_mem (A.smul_mem _ hr) (A.smul_mem _ hi), h2 ▸ A.add_mem (A.smul_mem _ hi) (A.smul_mem _ hr)⟩
lemma castTuple_mem {A : Submodule ℝ (RealTuple ι)} {u : RealTuple ι} (h : u ∈ A) : castTuple u ∈ extSpace A := by
  refine ⟨?_,?_⟩
  · exact h
  · have H : imTuple (castTuple u) = 0 := by ext i; rfl
    rw [H]; exact A.zero_mem
lemma extSpace_le {A : Submodule ℝ (RealTuple ι)} {P : Submodule ℂ (ι → ℂ)} (h : ∀ a ∈ A, castTuple a ∈ P) : extSpace A ≤ P := by
  intro z hz
  rw [← tuple_re_im z]
  exact P.add_mem (h _ hz.1) (P.smul_mem _ (h _ hz.2))
lemma extSpace_span (s : Set (RealTuple ι)) : extSpace (Submodule.span ℝ s) = Submodule.span ℂ (castTuple '' s) := by
  apply le_antisymm
  · apply extSpace_le
    change Submodule.span ℝ s ≤ ((Submodule.span ℂ (castTuple '' s)).restrictScalars ℝ).comap castTuple
    apply Submodule.span_le.mpr
    intro a ha; exact Submodule.subset_span ⟨a,ha,rfl⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨a,ha,rfl⟩; exact castTuple_mem (Submodule.subset_span ha)
lemma extSpace_finrank [Fintype ι] (A : Submodule ℝ (RealTuple ι)) : finrank ℂ (extSpace A) = finrank ℝ A := by
  let E : extSpace A ≃ₗ[ℝ] A × A :=
    { toFun := fun z => (⟨reTuple z.val,z.property.1⟩,⟨imTuple z.val,z.property.2⟩)
      invFun := fun p => ⟨_,(extSpace A).add_mem (castTuple_mem p.1.property) ((extSpace A).smul_mem Complex.I (castTuple_mem p.2.property))⟩
      left_inv := fun z => Subtype.ext (tuple_re_im z.val)
      right_inv := by intro p; ext i <;> simp [castTuple,reTuple,imTuple, Complex.mul_re,Complex.mul_im]
      map_add' := by intro u v; ext i <;> rfl
      map_smul' := by intro c z; ext i <;> simp [reTuple,imTuple] }
  have h := E.finrank_eq
  rw [finrank_prod,← finrank_mul_finrank ℝ ℂ,Complex.finrank_real_complex] at h
  omega
lemma extSpace_mono {A B : Submodule ℝ (RealTuple ι)} (h : A ≤ B) : extSpace A ≤ extSpace B := fun _ hz => ⟨h hz.1,h hz.2⟩
lemma extSpace_sup (A B : Submodule ℝ (RealTuple ι)) : extSpace (A ⊔ B) = extSpace A ⊔ extSpace B := by
  apply le_antisymm _ (sup_le (extSpace_mono le_sup_left) (extSpace_mono le_sup_right))
  apply extSpace_le
  intro a ha; obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp ha
  rw [map_add]; exact Submodule.add_mem_sup (castTuple_mem hu) (castTuple_mem hv)
lemma extSpace_bot : extSpace (⊥ : Submodule ℝ (RealTuple ι)) = ⊥ := by
  apply bot_unique; apply extSpace_le; rintro _ rfl; simp
lemma extSpace_top : extSpace (⊤ : Submodule ℝ (RealTuple ι)) = ⊤ := by
  apply top_unique; intro z _; exact ⟨trivial,trivial⟩
lemma extSpace_map {κ : Type} (A : Submodule ℝ (RealTuple ι)) (T : RealTuple ι →ₗ[ℝ] RealTuple κ) (S : (ι → ℂ) →ₗ[ℂ] (κ → ℂ)) (H : ∀ u, castTuple (T u) = S (castTuple u)) : extSpace (A.map T) = (extSpace A).map S := by
  apply le_antisymm
  · apply extSpace_le; rintro _ ⟨u,hu,rfl⟩; exact ⟨castTuple u,castTuple_mem hu,(H u).symm⟩
  · apply Submodule.map_le_iff_le_comap.mpr; apply extSpace_le
    intro u hu; change S (castTuple u) ∈ extSpace (A.map T); rw [← H]; exact castTuple_mem (Submodule.mem_map_of_mem hu)
lemma extSpace_range {κ : Type} (T : RealTuple ι →ₗ[ℝ] RealTuple κ) (S : (ι → ℂ) →ₗ[ℂ] (κ → ℂ)) (H : ∀ u, castTuple (T u) = S (castTuple u)) : extSpace T.range = S.range := by
  rw [← Submodule.map_top,extSpace_map _ T S H,extSpace_top,Submodule.map_top]
lemma castTuple_wedge {k : ℕ} (x : V) (u : Form k) : castTuple (wedge1 x u) = cwedge k (castTuple x) (castTuple u) := by
  funext t
  change (↑(∑ j : Fin (k+1), (-1:ℝ)^(j:ℕ) * x (t.val j) * u ⟨t.1 ∘ j.succAbove,t.2.comp (Fin.strictMono_succAbove j)⟩) : ℂ) = _
  push_cast; rfl
end
end E8So16InstantonComplex
