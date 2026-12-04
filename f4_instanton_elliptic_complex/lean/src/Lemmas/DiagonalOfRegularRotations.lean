import Lemmas.CompactOrbitNormal
import Lemmas.CompactAlbertOrbit
import Lemmas.RegularRotationVelocity
namespace F4InstantonComplex
noncomputable section
private abbrev op (g : V ≃ₗᵢ[ℝ] V) := g.toLinearIsometry.toContinuousLinearMap
private lemma orbit_id : (LinearIsometryEquiv.refl ℝ V) ∈ orbitGroup := ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩
private lemma orbit_comp (g f : V ≃ₗᵢ[ℝ] V) (hg : g ∈ orbitGroup) (hf : f ∈ orbitGroup) : g.trans f ∈ orbitGroup := by
  obtain ⟨gm,gs,gd⟩ := hg; obtain ⟨fm,fs,fd⟩ := hf
  refine ⟨fun p q => ?_, fun p q => ?_, fun p => ?_⟩
  · change liftOp (op f) (liftOp (op g) (cMul p q)) = _; rw [gm, fm]; rfl
  · change liftOp (op f) (liftOp (op g) (cSub p q)) = _; rw [gs, fs]; rfl
  · change cDet (liftOp (op f) (liftOp (op g) p)) = _; rw [fd,gd]
private theorem orbit_action {g : V ≃ₗᵢ[ℝ] V} (hg : g ∈ orbitGroup) : AlbertAction g := by
  let a := (traceCoordinates.trans ((Equiv.refl ℝ).prodCongr g.toLinearEquiv.toEquiv)).trans traceCoordinates.symm
  have ha (X : Albert) : a X = DX (liftOp (op g) (EX X)) := rfl
  obtain ⟨hm,hs,hd⟩ := hg
  refine ⟨a, fun v => ?_, fun X Y => ?_, fun X Y => ?_, fun X => ?_, fun X => ?_⟩
  · rw [ha, ← DX_zero v, EX_DX]; exact DX_zero _
  · have hh := congrArg DX (hm (EX X) (EX Y))
    simpa only [ha, cMul, DX_EX] using hh
  · have hh := congrArg DX (hs (EX X) (EX Y))
    simpa only [ha, cSub, DX_EX] using hh
  · have hh := congrArg Prod.fst (EX_DX (liftOp (op g) (EX X)))
    change jtrace (DX _) / 3 = jtrace X / 3 at hh
    rw [ha]; linarith
  · have hh := hd (EX X)
    simpa only [ha,cDet,DX_EX] using hh
private theorem action_symm {g : V ≃ₗᵢ[ℝ] V} (hg : AlbertAction g) : AlbertAction g.symm := by
  obtain ⟨a,hv,hm,hs,ht,hd⟩ := hg
  refine ⟨a.symm, fun v => ?_, fun X Y => ?_, fun X Y => ?_, fun X => ?_, fun X => ?_⟩
  · apply a.injective; simp [hv]
  · apply a.injective; simp [hm]
  · apply a.injective; simp [hs]
  · simpa using (ht (a.symm X)).symm
  · simpa using (hd (a.symm X)).symm
theorem diagonal_of_regular_rotations (hrot : ∀ i : Fin 26, 2 ≤ i.val → ∀ z : ℝ, ∃ g ∈ orbitGroup, g regularH = regularCurve i z) (ξ : V) : ∃ (s t : ℝ) (g : V ≃ₗᵢ[ℝ] V), AlbertAction g ∧ g ξ = diagV s t := by
  obtain ⟨g, hg, hn⟩ := compact_orbit_normal orbitGroup regularH ξ ⟨_, orbit_id⟩ (fun a ha b hb => orbit_comp a b ha hb) (compact_albert_orbit _)
  exact ⟨_, _, g.symm, action_symm (orbit_action hg), normal_regular_slots _ (fun i hi => hn _ _ (regularCurve_zero i) (hrot i hi) (regularCurve_deriv i))⟩
end
end F4InstantonComplex
