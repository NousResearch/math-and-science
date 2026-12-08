import Lemmas.LowRankCert
namespace E7Su8InstantonComplex.CubicCert
open LowRankCert
private instance (rs : List LowRankCert.Row) : FiniteDimensional ℂ (space rs) := FiniteDimensional.span_of_finite ℂ (rs.finite_toSet.image vec)
private lemma append_space (x y : List LowRankCert.Row) : space (x++y) = space x ⊔ space y := by unfold space; rw [←Submodule.span_union,←Set.image_union]; congr 2; ext; simp
private lemma vanish (rs : List LowRankCert.Row) (i : ℕ) (h : ∀ r ∈ rs, ∀ q ∈ r, q.1 ≠ i) : ∀ v ∈ space rs, v i = 0 := by
  let P := (LinearMap.proj (R:=ℂ) (φ:=fun _ : ℕ => ℂ) i).ker
  have H : space rs ≤ P := by
    apply Submodule.span_le.mpr; rintro _ ⟨r,hr,rfl⟩
    change ((LowRankCert.val r i : ℤ) : ℂ) = 0
    suffices LowRankCert.val r i = 0 by simp [this]
    apply List.sum_eq_zero; intro z hz; obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hz; simp [h r hr q hq]
  exact fun _ hv => H hv
theorem rank_blocks (l : List ℕ) (B : ℕ → List LowRankCert.Row) (t : ℕ → ℕ) (hl : l.Nodup) (hs : ∀ b, ∀ r ∈ B b, ∀ q ∈ r, t q.1=b) : Module.finrank ℂ (space (l.flatMap B)) = (l.map (fun b => Module.finrank ℂ (space (B b)))).sum := by
  induction l with
  | nil =>
    have he : space [] = ⊥ := by
      apply le_antisymm _ bot_le; apply Submodule.span_le.mpr; rintro _ ⟨r,hr,_⟩; cases hr
    change Module.finrank ℂ (space []) = 0; rw [he,finrank_bot]
  | cons a l ih =>
    obtain ⟨ha,hl⟩ := List.nodup_cons.mp hl
    have hd : Disjoint (space (B a)) (space (l.flatMap B)) := by
      apply Submodule.disjoint_def.mpr; intro v hv₁ hv₂; funext i; by_cases e : t i = a
      · apply vanish _ _ _ _ hv₂; intro r hr q hq eq; obtain ⟨b,hb,hr⟩ := List.mem_flatMap.mp hr
        exact ha ((e.symm.trans (eq ▸ hs b r hr q hq)) ▸ hb)
      · apply vanish _ _ _ _ hv₁; intro r hr q hq eq; exact e (eq ▸ hs a r hr q hq)
    have h := Submodule.finrank_sup_add_finrank_inf_eq (space (B a)) (space (l.flatMap B))
    rw [hd.eq_bot,finrank_bot,Nat.add_zero,ih hl] at h
    change Module.finrank ℂ (space (B a ++ l.flatMap B)) = _
    rw [append_space]; exact h
end E7Su8InstantonComplex.CubicCert
