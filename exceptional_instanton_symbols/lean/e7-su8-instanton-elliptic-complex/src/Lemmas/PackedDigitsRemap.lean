import Lemmas.LowRankCert
namespace E7Su8InstantonComplex.LowRankCert
def remap (f : ℕ → ℕ) (r : Row) : Row := r.map fun p => (f p.1,p.2)
lemma remap_finrank (xs : List Row) (f g : ℕ → ℕ) (hf : ∀ r ∈ xs, ∀ q ∈ r, g (f q.1) = q.1) : Module.finrank ℂ (space (xs.map (remap f))) = Module.finrank ℂ (space xs) := by
  let S := space (xs.map (remap f))
  have pull (r : Row) (hr : r ∈ xs) (i : ℕ) (hi : g (f i) = i) : val (remap f r) (f i) = val r i := by
    unfold val remap; rw [List.map_map]; congr 1; apply List.map_congr_left; intro p hp; dsimp; by_cases h : p.1=i <;> simp [h,show f p.1 = f i ↔ p.1=i from ⟨fun e => (hf r hr p hp).symm.trans ((congrArg g e).trans hi),congrArg f⟩]
  let K : (ℕ → ℂ) →ₗ[ℂ] (ℕ → ℂ) := { toFun := fun x i => if g (f i)=i then x (f i) else 0, map_add' := by intro x y; funext i; by_cases h : g (f i)=i <;> simp [h], map_smul' := by intro c x; funext i; by_cases h : g (f i)=i <;> simp [h] }
  have he (r : Row) (hr : r ∈ xs) : K (vec (remap f r)) = vec r := by
    funext i; change (if g (f i)=i then _ else 0) = _; split <;> rename_i h
    · exact congrArg (Int.cast : ℤ → ℂ) (pull r hr i h)
    · change 0 = ((val r i:ℤ):ℂ); have hz : val r i = 0 := by apply List.sum_eq_zero; intro z hz; obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hz; simp [show p.1 ≠ i by rintro e; apply h; exact e ▸ hf r hr p hp];
      simp [hz]
  have hmap : S.map K = space xs := by
    unfold S space; rw [Submodule.map_span]; congr 1; ext x; constructor
    · rintro ⟨_,⟨_,hq,rfl⟩,rfl⟩; obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hq; exact ⟨r,hr,he r hr |>.symm⟩
    · rintro ⟨r,hr,rfl⟩; exact ⟨_,⟨_,List.mem_map_of_mem hr,rfl⟩,he r hr⟩
  have inj : Function.Injective (K.domRestrict S) := by
    intro a b eq; apply Subtype.ext; funext j
    by_cases hj : ∃ i, g (f i)=i ∧ f i=j
    · obtain ⟨i,hi,rfl⟩ := hj; simpa [K,hi,LinearMap.domRestrict] using congrFun eq i
    · let P := (LinearMap.proj (R:=ℂ) (φ:=fun _ : ℕ => ℂ) j).ker
      have hP : S ≤ P := by
        apply Submodule.span_le.mpr; rintro _ ⟨r,hr,rfl⟩; obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr
        change ((val _ j:ℤ):ℂ) = 0; have hz : val (remap f q) j=0 := by apply List.sum_eq_zero; intro z hz; obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hz; obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hp; simp [show f u.1 ≠ j from fun e => hj ⟨_,hf q hq u hu,e⟩];
        simp [hz]
      exact (hP a.2).trans (hP b.2).symm
  rw [← hmap,←LinearMap.range_domRestrict,LinearMap.finrank_range_of_inj inj]
end E7Su8InstantonComplex.LowRankCert
