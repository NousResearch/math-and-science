import Lemmas.IdealColumns
namespace E8So16InstantonComplex
noncomputable section
private def tupWeight {k : ℕ} (t : IncTuple k) : Weight k := fun i => ⟨mass t i, by
  have h : mass t i ≤ ∑ j : Fin k, 1 := Finset.sum_le_sum (fun j _ => Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0 < 2)))
  simpa using Nat.lt_succ_of_le h⟩
private lemma weight_eq {k : ℕ} (t : IncTuple k) (w : Weight k) : (∀ i, mass t i = (w i).val) ↔ tupWeight t = w := by
  constructor
  · intro h; funext i; exact Fin.ext (h i)
  · rintro rfl; exact fun _ => rfl
lemma col_mass (n : ℕ) (g : Col n) : ∃ w : Fin 8 → ℕ, ∀ t, wedgeCol n g t ≠ 0 → ∀ i, mass t i = w i := by
  induction n with
  | zero => obtain ⟨w,h⟩ := quadratic_homogeneous; exact ⟨fun i => (w g i).val,h g⟩
  | succ n ih =>
    obtain ⟨a,g⟩ := g
    obtain ⟨w,hw⟩ := ih g
    refine ⟨fun i => (splitMask a >>> i.val) % 2 + w i,?_⟩
    intro t ht b
    by_contra hn
    apply ht
    simp only [wedgeCol,cwedge,LinearMap.coe_mk,AddHom.coe_mk]
    apply Finset.sum_eq_zero
    intro j _
    by_cases hj : t.1 j = a
    · let u : IncTuple (n+2) := ⟨t.1 ∘ j.succAbove, t.2.comp (Fin.strictMono_succAbove j)⟩
      have hz : wedgeCol n g u = 0 := by
        by_contra h
        apply hn
        rw [mass,Fin.sum_univ_succAbove _ j,hj]
        exact congrArg _ (hw u h b)
      change _ * _ * wedgeCol n g u = _
      rw [hz,mul_zero]
    · simp [axis, Pi.single_eq_of_ne hj]
private def coordBlock {k : ℕ} (w : Weight k) := rowFilter (fun t => tupWeight t = w)
private lemma stableIdeal : ∀ (k : ℕ) (w : Weight k) (v : CF k), v ∈ splitIdeal k → coordBlock w v ∈ splitIdeal k
  | 0,w,v,h => by change v = 0 at h; subst v; simp
  | 1,w,v,h => by change v = 0 at h; subst v; simp
  | n+2,w,v,h => by
    rw [ideal_columns] at h ⊢
    induction h using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨g,rfl⟩ := hu
      obtain ⟨q,hq⟩ := col_mass n g
      by_cases hw : ∀ i, q i = (w i).val
      · have eid : coordBlock w (wedgeCol n g) = wedgeCol n g := by
          ext t; by_cases ht : wedgeCol n g t = 0
          · simp [coordBlock,rowFilter,ht]
          · have hw' := (weight_eq t w).mp (fun i => (hq t ht i).trans (hw i)); simp [coordBlock,rowFilter,hw']
        rw [eid]; exact Submodule.subset_span ⟨g,rfl⟩
      · have ez : coordBlock w (wedgeCol n g) = 0 := by
          ext t; by_cases ht : wedgeCol n g t = 0
          · simp [coordBlock,rowFilter,ht]
          · have hw' : tupWeight t ≠ w := fun h => hw fun i => (hq t ht i).symm.trans ((weight_eq t w).mpr h i)
            simp [coordBlock,rowFilter,hw']
        rw [ez]; exact Submodule.zero_mem _
    | zero => simp
    | add x y _ _ hx hy => simpa only [map_add] using Submodule.add_mem _ hx hy
    | smul a x _ hx => simpa only [map_smul] using Submodule.smul_mem _ a hx
private lemma block_finrank_from_invariance (k : ℕ) (V' : Submodule ℂ (CF k)) (stable : ∀ w u, u ∈ V' → coordBlock w u ∈ V') : Module.finrank ℂ V' = ∑ w : Weight k, Module.finrank ℂ (V'.map (coordBlock w)) := by
  classical
  let S (w : Weight k) := V'.map (coordBlock w)
  have evalB (w : Weight k) (v : CF k) (t : IncTuple k) : coordBlock w v t = if tupWeight t = w then v t else 0 := by simp [coordBlock,rowFilter]
  have cover (v : CF k) : ∑ w : Weight k, coordBlock w v = v := by ext t; simp [Finset.sum_apply, evalB]
  have pure (i j : Weight k) (v : S j) : coordBlock i v.val = if i=j then v.val else 0 := by
    obtain ⟨u,_,hu⟩ := v.property
    rw [← hu]; ext t; simp only [evalB]; split_ifs <;> simp_all
  let f : V' →ₗ[ℂ] ((w : Weight k) → S w) := { toFun := fun u w => ⟨coordBlock w u.val, ⟨_,u.property,rfl⟩⟩, map_add' := by intro x y; ext w t; exact congrFun (map_add (coordBlock _) x.val y.val) t, map_smul' := by intro c x; ext w t; exact congrFun (map_smul (coordBlock _) c x.val) t }
  have hf : Function.Bijective f := by
    constructor
    · intro u v h; apply Subtype.ext
      rw [← cover u.val, ← cover v.val]
      exact Finset.sum_congr rfl fun w _ => congrArg Subtype.val (congrFun h w)
    · intro v
      have hm (w) : (v w).val ∈ V' := by obtain ⟨u,hu,h⟩ := (v w).property; rw [← h]; exact stable w u hu
      refine ⟨⟨∑ w, (v w).val, V'.sum_mem fun w _ => hm w⟩,?_⟩
      funext i; apply Subtype.ext
      change coordBlock i (∑ w, (v w).val) = (v i).val
      simp [map_sum,pure]
  exact (LinearEquiv.ofBijective f hf).finrank_eq.trans (Module.finrank_pi_fintype ℂ)
theorem weight_blocks (k : ℕ) (d : Bool) : idealDim k d = blockTotal k d := by
  classical
  let P := rowFilter (notDeleted (k:=k) d)
  have hcomm (w : Weight k) (v : CF k) : P (coordBlock w v) = coordBlock w (P v) := by
    ext t; by_cases hp : notDeleted d t <;> by_cases hw : tupWeight t = w <;> simp [P,coordBlock,rowFilter,hp,hw]
  have H := block_finrank_from_invariance k ((splitIdeal k).map P) (by
    intro w u hu; obtain ⟨v,hv,rfl⟩ := hu; exact ⟨coordBlock w v, stableIdeal k w v hv,hcomm w v⟩)
  refine H.trans (Finset.sum_congr rfl ?_)
  intro w _
  have e : (coordBlock w).comp P = rowFilter (fun t => notDeleted d t ∧ ∀ i, mass t i = (w i).val) := by
    ext v t; by_cases hp : notDeleted d t <;> by_cases hw : tupWeight t = w <;> simp [P,coordBlock,rowFilter,weight_eq,hp,hw]
  rw [← Submodule.map_comp,e]
def blockMatrix (n : ℕ) (d : Bool) (w : Weight (n+2)) : Matrix (IncTuple (n+2)) (Col n) ℂ := fun t g => rowFilter (fun s => notDeleted d s ∧ ∀ i, mass s i = (w i).val) (wedgeCol n g) t
lemma blockTotal_matrix (n : ℕ) (d : Bool) : blockTotal (n+2) d = ∑ w : Weight (n+2), (blockMatrix n d w).rank := by
  unfold blockTotal
  apply Finset.sum_congr rfl
  intro w _
  rw [Matrix.rank_eq_finrank_span_cols,projected_columns]
  rfl
end
end E8So16InstantonComplex
