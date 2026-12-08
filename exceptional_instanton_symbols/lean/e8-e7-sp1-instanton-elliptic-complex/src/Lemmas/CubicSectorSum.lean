import Lemmas.CubicFastRows
import Lemmas.CubicSectorIds
namespace E8E7Sp1InstantonComplex.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 8192
private theorem pairBounds : ∀ g : G, (pairs g).all (fun p => decide (p.1 < 112 ∧ p.2.1 < 112)) = true := by decide +kernel
def keyWt (n : ℕ) := wt (n%112) + wt (n/112%112) + wt (n/(112*112))
private lemma wt_add3 (i j k : ℕ) (hi : i<112) (hj : j<112) : keyWt (add3 i j k) = wt i + wt j + wt k := by
  unfold keyWt add3; rw [show (i+112*(j+112*k))%112=i by omega,show (i+112*(j+112*k))/112%112=j by omega,show (i+112*(j+112*k))/(112*112)=k by omega]
theorem row3_support (d : Bool) (g : G) (a : ℕ) (ha : a<112) (p : ℕ × ℤ) (hp : p ∈ row3 d g a) : keyWt p.1 = gw g + wt a := by
  obtain ⟨⟨i,j,v⟩,hm,h⟩ := List.mem_filterMap.mp hp
  have hw := beq_iff_eq.mp (List.all_eq_true.mp (pair_weight g) _ hm)
  have hb := of_decide_eq_true (List.all_eq_true.mp (pairBounds g) _ hm)
  change i < 112 ∧ j < 112 at hb; change wt i + wt j = gw g at hw
  dsimp only at h; split_ifs at h <;> try contradiction
  all_goals cases h <;> simp only [wt_add3 _ _ _ ha hb.1,wt_add3 _ _ _ hb.1 ha,wt_add3 _ _ _ hb.1 hb.2] <;> omega
private instance (rs : List Sparse.Row) : FiniteDimensional ℂ (Sparse.space rs) := FiniteDimensional.span_of_finite ℂ (rs.finite_toSet.image Sparse.vec)
private lemma append_space (x y : List Sparse.Row) : Sparse.space (x++y) = Sparse.space x ⊔ Sparse.space y := by unfold Sparse.space; rw [←Submodule.span_union,←Set.image_union]; congr 2; ext; simp
private lemma vanish (rs : List Sparse.Row) (i : ℕ) (h : ∀ r ∈ rs, ∀ q ∈ r, q.1 ≠ i) : ∀ v ∈ Sparse.space rs, v i = 0 := by
  let P := (LinearMap.proj (R:=ℂ) (φ:=fun _ : ℕ => ℂ) i).ker
  have H : Sparse.space rs ≤ P := by
    apply Submodule.span_le.mpr; rintro _ ⟨r,hr,rfl⟩
    change ((Sparse.val r i : ℤ) : ℂ) = 0
    suffices Sparse.val r i = 0 by simp [this]
    apply List.sum_eq_zero; intro z hz; obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hz; simp [h r hr q hq]
  exact fun _ hv => H hv
theorem rank_blocks (l : List ℕ) (B : ℕ → List Sparse.Row) (t : ℕ → ℕ) (hl : l.Nodup) (hs : ∀ b, ∀ r ∈ B b, ∀ q ∈ r, t q.1=b) : Module.finrank ℂ (Sparse.space (l.flatMap B)) = (l.map (fun b => Module.finrank ℂ (Sparse.space (B b)))).sum := by
  induction l with
  | nil =>
    have he : Sparse.space [] = ⊥ := by apply le_antisymm _ bot_le; apply Submodule.span_le.mpr; rintro _ ⟨r,hr,_⟩; cases hr
    change Module.finrank ℂ (Sparse.space []) = 0; rw [he,finrank_bot]
  | cons a l ih =>
    obtain ⟨ha,hl⟩ := List.nodup_cons.mp hl
    have hd : Disjoint (Sparse.space (B a)) (Sparse.space (l.flatMap B)) := by
      apply Submodule.disjoint_def.mpr; intro v hv₁ hv₂; funext i; by_cases e : t i = a
      · apply vanish _ _ _ _ hv₂; intro r hr q hq eq; obtain ⟨b,hb,hr⟩ := List.mem_flatMap.mp hr
        exact ha ((e.symm.trans (eq ▸ hs b r hr q hq)) ▸ hb)
      · apply vanish _ _ _ _ hv₁; intro r hr q hq eq; exact e (eq ▸ hs a r hr q hq)
    have h := Submodule.finrank_sup_add_finrank_inf_eq (Sparse.space (B a)) (Sparse.space (l.flatMap B))
    rw [hd.eq_bot,finrank_bot,Nat.add_zero,ih hl] at h
    change Module.finrank ℂ (Sparse.space (B a ++ l.flatMap B)) = _
    rw [append_space]; exact h
theorem cubic_block_sum (d e : Bool) (l : List ℕ) (hn : l.Nodup) : Module.finrank ℂ (Sparse.space (l.flatMap (cubBlock d e))) = (l.map fun w => Module.finrank ℂ (Sparse.space (cubBlock d e w))).sum := by
  apply rank_blocks _ _ keyWt hn
  intro w r hr q hq; obtain ⟨⟨g,a⟩,hm,rfl⟩ := List.mem_map.mp hr
  obtain ⟨ha,_,_,hw⟩ := (cubIds_iff d e w g a).mp hm
  exact (row3_support d g a ha q hq).trans hw
end E8E7Sp1InstantonComplex.Replay
