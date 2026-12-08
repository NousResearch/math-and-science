import Lemmas.SymbolDefinitions
namespace CartanClassicalInstantonSymbols
variable {ι : Type*}
noncomputable def altPull {k : ℕ} (f : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) : Alt ι k ≃ₗ[ℝ] Alt ι k := AlternatingMap.domLCongr ℝ ℝ (Fin k) ℝ f.symm
@[simp] theorem altPull_eval {k} (f : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) (w : Alt ι k) (v) : altPull f w v = w (fun i => f (v i)) := rfl
@[simp] theorem altPull_inverse {k} (f : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) (w : Alt ι k) : altPull f.symm (altPull f w) = w := by ext v; simp
@[simp] theorem altPull_apply_inverse {k} (f : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) (w : Alt ι k) : altPull f (altPull f.symm w) = w := by ext v; simp
variable [Fintype ι]
theorem altPull_wedge {k : ℕ} (f : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) (x y : ι → ℝ) (h : ∀ t, dotProduct x (f t) = dotProduct y t) (w : Alt ι k) : altPull f (wedge1 x w) = wedge1 y (altPull f w) := by
  ext v
  simp only [altPull_eval, wedge1, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.compAlternatingMap_apply, AlternatingMap.domDomCongr_apply, AlternatingMap.domCoprod_apply, sum_apply]
  apply congrArg _
  apply Finset.sum_congr rfl; intro s _
  induction s using Quotient.inductionOn with
  | _ σ =>
    rw [AlternatingMap.domCoprod.summand_mk'', AlternatingMap.domCoprod.summand_mk'']
    simp [MultilinearMap.domDomCongr_apply, MultilinearMap.domCoprod_apply, altPull_eval, covec_apply, Function.comp_def, h]
private noncomputable def orbitNext {k} (S : Submodule ℝ (Alt ι k)) := Submodule.span ℝ {η : Alt ι (k+1) | ∃ x : ι → ℝ, ∃ w ∈ S, η = wedge1 x w}
private theorem orbitNextIncl {k} (S : Submodule ℝ (Alt ι k)) (f : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) (hs : ∀ w ∈ S, altPull f w ∈ S) : ∀ z ∈ orbitNext S, altPull f z ∈ orbitNext S := by
  classical
  intro z hz
  induction hz using Submodule.span_induction with
  | mem w hw =>
    rcases hw with ⟨x, w, hw, rfl⟩
    let A := LinearMap.toMatrix' f.toLinearMap
    have hd (t) : dotProduct x (f t) = dotProduct (Matrix.vecMul x A) t := by
      rw [← Matrix.dotProduct_mulVec]; congr 1; exact (LinearMap.toMatrix'_mulVec _ _).symm
    rw [altPull_wedge _ _ _ hd]
    exact Submodule.subset_span ⟨_, _, hs w hw, rfl⟩
  | zero => simp
  | add u v _ _ hu hv => simpa only [map_add] using (orbitNext S).add_mem hu hv
  | smul a u _ hu => simpa only [map_smul] using (orbitNext S).smul_mem a hu
private theorem orbitNextIff {k} (S : Submodule ℝ (Alt ι k)) (f : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) (hs : ∀ w, altPull f w ∈ S ↔ w ∈ S) : ∀ z, altPull f z ∈ orbitNext S ↔ z ∈ orbitNext S := by
  intro z
  refine ⟨fun h => ?_, orbitNextIncl S f (fun w => (hs w).mpr) z⟩
  have hs' (w) (h : w ∈ S) : altPull f.symm w ∈ S := (hs _).mp (by simpa only [altPull_apply_inverse] using h)
  simpa only [altPull_inverse] using orbitNextIncl S f.symm hs' _ h

theorem symbol_pullback (K : Submodule ℝ (Alt ι 2)) (f : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) (hK : ∀ w, altPull f w ∈ K ↔ w ∈ K) (x y : ι → ℝ) (hd : ∀ t, dotProduct x (f t) = dotProduct y t) : (ExactAt1 K x → ExactAt1 K y) ∧ (ExactAt2 K x → ExactAt2 K y) ∧ (ExactAt3 K x → ExactAt3 K y) := by
  have hn := fun {k} (w : Alt ι k) => altPull_wedge f x y hd w
  have h3 : ∀ w, altPull f w ∈ I3 K ↔ w ∈ I3 K := orbitNextIff K f hK
  have h4 : ∀ w, altPull f w ∈ I4 K ↔ w ∈ I4 K := orbitNextIff (I3 K) f h3
  refine ⟨?_, ?_, ?_⟩
  · intro hx w hw
    obtain ⟨u, rfl⟩ := (altPull f).surjective w
    obtain ⟨c, hc⟩ := hx u ((hK _).mp (by rwa [hn]))
    have he : altPull f (covec x) = covec y := by ext v; exact hd _
    exact ⟨c, by rw [hc, map_smul, he]⟩
  · intro hx w hw
    obtain ⟨u, rfl⟩ := (altPull f).surjective w
    obtain ⟨a, ha⟩ := hx u ((h3 _).mp (by rwa [hn]))
    refine ⟨altPull f a, ?_⟩
    change _ ∈ K
    simpa only [map_sub, hn] using (hK _).mpr ha
  · intro hx w hw
    obtain ⟨u, rfl⟩ := (altPull f).surjective w
    obtain ⟨a, ha⟩ := hx u ((h4 _).mp (by rwa [hn]))
    refine ⟨altPull f a, ?_⟩
    simpa only [map_sub, hn] using (h3 _).mpr ha

theorem symbol_smul (K : Submodule ℝ (Alt ι 2)) (r : ℝ) (hr : r ≠ 0) (x : ι → ℝ) : (ExactAt1 K x → ExactAt1 K (r • x)) ∧ (ExactAt2 K x → ExactAt2 K (r • x)) ∧ (ExactAt3 K x → ExactAt3 K (r • x)) := by
  let f := LinearEquiv.smulOfNeZero ℝ (ι → ℝ) r hr
  apply symbol_pullback K f _ x (r • x)
  · intro t; simp [f, dotProduct_smul, smul_dotProduct]
  · intro w
    have hh : altPull f w = (r^2) • w := by
      ext v
      change w (fun i => r • v i) = (r^2) • w v
      simpa using w.map_smul_univ (fun _ => r) v
    rw [hh]; exact K.smul_mem_iff (pow_ne_zero _ hr)
end CartanClassicalInstantonSymbols
