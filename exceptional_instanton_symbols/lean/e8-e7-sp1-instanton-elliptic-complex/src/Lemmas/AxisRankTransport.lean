import Lemmas.AxisPull
namespace E8E7Sp1InstantonComplex
noncomputable section
theorem axis_rank_transport (e : CV ≃ₗ[ℂ] CV) (h2 : (splitIdeal false 2).map (AxisPull e 2).toLinearMap ≤ splitIdeal false 2) (k : ℕ) (x : CV) : splitRank k (AxisPull1 e x) = splitRank k x := by
  have hr : (LinearMap.range (cwedge k x)).map (AxisPull e (k+1)).toLinearMap = LinearMap.range (cwedge k (AxisPull1 e x)) := by
    ext z; constructor
    · rintro ⟨_,⟨a,rfl⟩,rfl⟩; exact ⟨_,(AxisPullWedge e x a).symm⟩
    · rintro ⟨b,rfl⟩; obtain ⟨a,rfl⟩ := (AxisPull e k).surjective b; exact ⟨_,⟨a,rfl⟩,AxisPullWedge e x a⟩
  unfold splitRank; congr 1
  have H := (AxisPull e (k+1)).finrank_map_eq (splitIdeal false (k+1) ⊔ LinearMap.range (cwedge k x))
  rw [Submodule.map_sup,hr,axis_pull_ideal e false h2] at H; exact H
theorem axis_rank_smul (k : ℕ) {c : ℂ} (hc : c ≠ 0) (x : CV) : splitRank k (c • x) = splitRank k x := by
  have H : cwedge k (c • x) = c • cwedge k x := by
    ext a t; simp [cwedge, Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
  unfold splitRank; rw [H,LinearMap.range_smul _ _ hc]
end
end E8E7Sp1InstantonComplex
