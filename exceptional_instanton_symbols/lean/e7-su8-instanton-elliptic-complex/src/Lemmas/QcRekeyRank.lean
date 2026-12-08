import Lemmas.LowRankCert
namespace E7Su8InstantonComplex.LowRankCert
/-- Replace sparse coordinate keys, retaining entries and list order. -/
def changeKeys (key : ℕ → ℕ) (r : Row) : Row := r.map fun p => (key p.1,p.2)
private def pushKeys (key back : ℕ → ℕ) : (ℕ → ℂ) →ₗ[ℂ] (ℕ → ℂ) where
  toFun x j := if key (back j) = j then x (back j) else 0
  map_add' x y := by funext j; by_cases h : key (back j) = j <;> simp [h]
  map_smul' c x := by funext j; by_cases h : key (back j) = j <;> simp [h]
private theorem val_changeKeys (key back : ℕ → ℕ) (r : Row) (h : ∀ p ∈ r, back (key p.1) = p.1) (j : ℕ) : val (changeKeys key r) j = if key (back j) = j then val r (back j) else 0 := by
  induction r with
  | nil => simp [changeKeys,val]
  | cons p r ih =>
    have hp := h p (by simp)
    have ht := ih (fun q hq => h q (by simp [hq]))
    change (if key p.1 = j then p.2 else 0) + val (changeKeys key r) j = if key (back j) = j then (if p.1 = back j then p.2 else 0) + val r (back j) else 0
    rw [ht]; by_cases hj : key p.1 = j
    · subst j; simp [hp]
    · by_cases hb : key (back j) = j
      · have hn : p.1 ≠ back j := fun e => hj ((congrArg key e).trans hb)
        simp [hj,hb,hn]
      · simp [hj,hb]
private theorem vec_changeKeys (key back : ℕ → ℕ) (r : Row) (h : ∀ p ∈ r, back (key p.1) = p.1) : vec (changeKeys key r) = pushKeys key back (vec r) := by
  funext j; change (val (changeKeys key r) j : ℂ) = if key (back j) = j then (val r (back j) : ℂ) else 0
  rw [val_changeKeys key back r h]; split <;> simp
private theorem rank_changeKeys_le (key back : ℕ → ℕ) (rs : List Row) (h : ∀ r ∈ rs, ∀ p ∈ r, back (key p.1) = p.1) : Module.finrank ℂ (space (rs.map (changeKeys key))) ≤ Module.finrank ℂ (space rs) := by
  have : Module.Finite ℂ (space rs) := Module.Finite.span_of_finite ℂ (rs.finite_toSet.image vec)
  have he : space (rs.map (changeKeys key)) = (space rs).map (pushKeys key back) := by
    simp only [space,Submodule.map_span,Set.image_image]
    congr 1; ext v; constructor
    · rintro ⟨r, hr, rfl⟩; obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hr
      exact ⟨a,ha,(vec_changeKeys key back a (h a ha)).symm⟩
    · rintro ⟨a,ha,rfl⟩; exact ⟨_,List.mem_map_of_mem ha,vec_changeKeys key back a (h a ha)⟩
  rw [he]; exact Submodule.finrank_map_le _ _
theorem finrank_changeKeys (key back : ℕ → ℕ) (rs : List Row) (h : ∀ r ∈ rs, ∀ p ∈ r, back (key p.1) = p.1) : Module.finrank ℂ (space (rs.map (changeKeys key))) = Module.finrank ℂ (space rs) := by
  apply le_antisymm (rank_changeKeys_le key back rs h)
  have h' : ∀ r ∈ rs.map (changeKeys key), ∀ p ∈ r, key (back p.1) = p.1 := by
    intro r hr p hp; obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hr
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    exact congrArg key (h a ha q hq)
  have e : (rs.map (changeKeys key)).map (changeKeys back) = rs := by
    rw [List.map_map]; conv_rhs => rw [← List.map_id rs]
    apply List.map_congr_left; intro r hr; dsimp [changeKeys]; rw [List.map_map]
    conv_rhs => rw [← List.map_id r]
    apply List.map_congr_left; intro p hp; exact Prod.ext (h r hr p hp) rfl
  exact (congrArg (fun m => Module.finrank ℂ (space m)) e).symm.le.trans (rank_changeKeys_le back key _ h')
end E7Su8InstantonComplex.LowRankCert
