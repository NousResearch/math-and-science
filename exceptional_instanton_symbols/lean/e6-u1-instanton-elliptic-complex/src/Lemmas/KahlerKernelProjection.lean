import Lemmas.CubicSynthesis
namespace E6InstantonComplex
noncomputable section
private theorem synth_apply_sum (G : Submodule ℝ (Form 2)) (u : Fin 54 → G) : cubicSynthesis G u = ∑ i, wedge1 (eVec i) (u i : Form 2) := by classical simp [cubicSynthesis, LinearMap.sum_apply]
def cubicCenterProjection (F : Submodule ℝ (Form 2)) (l : Form 2 →ₗ[ℝ] ℝ) : (cubicSynthesis F).ker →ₗ[ℝ] (Fin 54 → ℝ) := (LinearMap.pi fun i => (l.comp F.subtype).comp (LinearMap.proj i)).domRestrict _
set_option maxRecDepth 8000 in
theorem kahlerKernelProjection (G : Submodule ℝ (Form 2)) (w : Form 2) (l : Form 2 →ₗ[ℝ] ℝ) (hG : G ≤ l.ker) (hw : l w = 1) (hinj : (cubicSynthesis G).ker = ⊥) (habs : ∀ i, wedge1 (eVec i) w ∈ (cubicSynthesis G).range) : ∃ e : (cubicSynthesis (G ⊔ Submodule.span ℝ {w})).ker ≃ₗ[ℝ] (Fin 54 → ℝ), ∀ z i, e z i = l (z.val i : Form 2) := by
  classical
  let F := G ⊔ Submodule.span ℝ {w}
  let inc : G →ₗ[ℝ] F := Submodule.inclusion le_sup_left
  have hinc (u : Fin 54 → G) : cubicSynthesis F (fun i => inc (u i)) = cubicSynthesis G u := by rw [synth_apply_sum,synth_apply_sum]; rfl
  have hli (x : G) : l (inc x : Form 2) = 0 := hG x.property
  let p := cubicCenterProjection F l
  suffices h : Function.Bijective p from ⟨LinearEquiv.ofBijective p h,fun _ _ => rfl⟩
  constructor
  · apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro z hz
    have hz' (i : Fin 54) : l (z.val i : Form 2) = 0 := congrFun hz i
    have hmem (i : Fin 54) : (z.val i : Form 2) ∈ G := by
      obtain ⟨a,ha,b,hb,e⟩ := Submodule.mem_sup.mp (z.val i).property
      obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hb
      have he := congrArg l e
      have hla : l a = 0 := hG ha
      simp [hz',map_add,map_smul,hla,hw] at he
      simpa [←e,he] using ha
    let u : Fin 54 → G := fun i => ⟨z.val i,hmem i⟩
    have he : (fun i => inc (u i)) = z.val := rfl
    have hu : cubicSynthesis G u = 0 := by rw [← hinc,he]; exact z.property
    have hu0 := LinearMap.ker_eq_bot'.mp hinj u hu
    apply Subtype.ext
    funext i; apply Subtype.ext
    exact congrArg (fun x : G => (x : Form 2)) (congrFun hu0 i)
  · intro c
    let wc : F := ⟨w,(show Submodule.span ℝ {w} ≤ F from le_sup_right) (Submodule.subset_span (Set.mem_singleton w))⟩
    let t : Fin 54 → F := fun i => c i • wc
    have ht : cubicSynthesis F t ∈ (cubicSynthesis G).range := by rw [synth_apply_sum]; apply Submodule.sum_mem; intro i _; change wedge1 (eVec i) (c i • w) ∈ _; rw [map_smul]; exact Submodule.smul_mem _ (c i) (habs i)
    obtain ⟨u,hu⟩ := ht
    let v : Fin 54 → F := t - fun i => inc (u i)
    have hv : v ∈ (cubicSynthesis F).ker := by rw [LinearMap.mem_ker]; dsimp only [v]; rw [map_sub,hinc,hu,sub_self]
    refine ⟨(⟨v,hv⟩ : (cubicSynthesis F).ker),?_⟩
    funext i
    change l ((c i) • w - (inc (u i) : Form 2)) = c i
    simp [hli,hw]
end
end E6InstantonComplex
