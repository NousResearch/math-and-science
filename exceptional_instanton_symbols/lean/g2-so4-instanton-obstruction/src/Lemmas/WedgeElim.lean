import Lemmas.Data
namespace G2So4InstantonObstruction
namespace WElim
set_option linter.unusedSectionVars false
variable {R : Type} [CommRing R] [DecidableEq R] {n : ℕ}
def clean (v : Vector R n) (k : Fin n) (w : Vector R n) :=
  if w.get k = 0 then w else v.zipWith (fun a b => v.get k * b - w.get k * a) w
def count : List (Vector R n) → ℕ
  | [] => 0
  | v :: l => match (List.finRange n).find? (fun i => v.get i ≠ 0) with
    | none => count l
    | some k => count (l.map (clean v k)) + 1
termination_by l => l.length
variable (φ : R →+* ℝ) (hf : Function.Injective φ)
def rval (v : Vector R n) : Fin n → ℝ := fun i => φ (v.get i)
def space (l : List (Vector R n)) := Submodule.span ℝ (rval φ '' {x | x ∈ l})
lemma mem_space {l : List (Vector R n)} {x : Vector R n} (hx : x ∈ l) : rval φ x ∈ space φ l := Submodule.subset_span ⟨_, hx, rfl⟩
lemma space_cons (v : Vector R n) (l : List (Vector R n)) : space φ (v :: l) = (ℝ ∙ rval φ v) ⊔ space φ l := by
  unfold space
  rw [← Submodule.span_insert]
  congr 1; ext z; simp [Set.mem_image, List.mem_cons]; aesop
lemma clean_value (v : Vector R n) (k : Fin n) (w : Vector R n) (hw : w.get k ≠ 0) : rval φ (clean v k w) = (φ (v.get k)) • rval φ w - (φ (w.get k)) • rval φ v := by
  simp only [clean, hw, ↓reduceIte]
  ext j; simp [rval, Vector.get_eq_getElem]
include hf
lemma span_clean (v : Vector R n) (k : Fin n) (hp : v.get k ≠ 0) (l : List (Vector R n)) : space φ (v :: l) = space φ (v :: l.map (clean v k)) := by
  have hφ : φ (v.get k) ≠ 0 := fun h => hp (hf (h.trans φ.map_zero.symm))
  apply le_antisymm <;> apply Submodule.span_le.mpr
  · rintro _ ⟨w, hw, rfl⟩
    rcases List.mem_cons.mp hw with rfl | hw
    · exact mem_space φ (by simp)
    have hv := mem_space φ (l := v :: l.map (clean v k)) (x := v) (by simp)
    have hz := mem_space φ (l := v :: l.map (clean v k)) (x := clean v k w) (by simp [List.mem_map_of_mem hw])
    by_cases hwk : w.get k = 0
    · simpa [clean, hwk] using hz
    rw [clean_value φ v k w hwk] at hz
    exact (Submodule.smul_mem_iff _ hφ).mp (by simpa using Submodule.add_mem _ hz (Submodule.smul_mem _ (φ (w.get k)) hv))
  · rintro _ ⟨z, hz, rfl⟩
    rcases List.mem_cons.mp hz with rfl | hz
    · exact mem_space φ (by simp)
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hz
    have hv := mem_space φ (l := v :: l) (x := v) (by simp)
    have hw' := mem_space φ (l := v :: l) (x := w) (by simp [hw])
    by_cases hwk : w.get k = 0
    · simpa [clean, hwk] using hw'
    rw [clean_value φ v k w hwk]
    exact Submodule.sub_mem _ (Submodule.smul_mem _ _ hw') (Submodule.smul_mem _ _ hv)
lemma count_correct (l : List (Vector R n)) : Module.finrank ℝ (space φ l) = count l := by
  induction l using count.induct with
  | case1 =>
    have he : space φ ([] : List (Vector R n)) = ⊥ := by
      apply le_antisymm _ bot_le; apply Submodule.span_le.mpr; rintro _ ⟨x,hx,rfl⟩; simp at hx
    rw [he, finrank_bot, count]
  | case2 v l hn ih =>
    have hz : rval φ v = 0 := by
      ext i
      have := List.find?_eq_none.mp hn i (List.mem_finRange i)
      simp_all [rval]
    rw [count, hn, space_cons, hz, Submodule.span_zero_singleton, bot_sup_eq]; exact ih
  | case3 v l k hk ih =>
    have hp : v.get k ≠ 0 := by simpa using List.find?_some hk
    have hφ : φ (v.get k) ≠ 0 := fun h => hp (hf (h.trans φ.map_zero.symm))
    let S := space φ (l.map (clean v k))
    have hs : S ≤ LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) k) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨_, hw, rfl⟩
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp hw
      change rval φ (clean v k w) k = 0
      by_cases hwk : w.get k = 0
      · simp [clean, hwk, rval]
      · rw [clean_value φ v k w hwk]; simp [rval, mul_comm]
    have hv : rval φ v ∉ S := fun h => hφ (hs h)
    have hv0 : rval φ v ≠ 0 := fun h => hv (h ▸ S.zero_mem)
    have hr := Submodule.finrank_sup_add_finrank_inf_eq S (ℝ ∙ rval φ v)
    rw [(Submodule.disjoint_span_singleton_of_notMem hv).eq_bot, finrank_bot, finrank_span_singleton hv0, add_zero, sup_comm] at hr
    change Module.finrank ℝ (space φ (l.attach.map (fun x => clean v k x.1))) = count (l.attach.map (fun x => clean v k x.1)) at ih
    rw [List.attach_map_val] at ih
    rw [count, hk, span_clean φ hf v k hp, space_cons]
    exact hr.trans (congrArg (· + 1) ih)
end WElim
end G2So4InstantonObstruction
