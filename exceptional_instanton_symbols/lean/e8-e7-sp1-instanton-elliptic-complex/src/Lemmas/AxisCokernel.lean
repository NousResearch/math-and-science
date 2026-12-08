import Lemmas.SplitModel
namespace E8E7Sp1InstantonComplex
noncomputable section
open Module LinearMap
private def axisTupleSetEquiv {n k : ℕ} : {t : Fin k → Fin n // StrictMono t} ≃ {s : Finset (Fin n) // s.card = k} where
  toFun t := ⟨Finset.univ.image t.val, by rw [Finset.card_image_of_injective _ t.2.injective]; simp⟩
  invFun s := ⟨s.val.orderEmbOfFin s.property, (s.val.orderEmbOfFin s.property).strictMono⟩
  left_inv t := by apply Subtype.ext; symm; apply Finset.orderEmbOfFin_unique _ _ t.2; intro i; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  right_inv s := Subtype.ext (Finset.image_orderEmbOfFin_univ _ _)
private def dropFirst {k : ℕ} (t : IncTuple (k+1)) : IncTuple k := ⟨t.1 ∘ Fin.succ, t.2.comp Fin.strictMono_succ⟩
private lemma axisWedge_apply {k : ℕ} (u : CF k) (t : IncTuple (k+1)) : cwedge k (axis 0) u t = if t.1 0 = 0 then u (dropFirst t) else 0 := by
  unfold cwedge
  rw [LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_eq_single (0 : Fin (k+1))]
  · split_ifs with h
    · simp [axis,h,dropFirst]
    · simp [axis,Pi.single_eq_of_ne h]
  · intro j _ hj
    have H := t.2 (Fin.pos_iff_ne_zero.mpr hj)
    have hn : t.1 j ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) H)
    simp [axis,Pi.single_eq_of_ne hn]
  · simp
private lemma all_nonzero {k : ℕ} (t : IncTuple (k+1)) : (∀ i, t.1 i ≠ 0) ↔ t.1 0 ≠ 0 := by
  refine ⟨fun h => h 0, fun h i => ?_⟩
  exact ne_of_gt ((Fin.pos_iff_ne_zero.mpr h).trans_le (t.2.monotone (Fin.zero_le i)))
lemma range_axis (k : ℕ) : LinearMap.range (cwedge k (axis 0)) = LinearMap.ker (rowFilter (notDeleted (k:=k+1) true)) := by
  classical
  ext v
  constructor
  · rintro ⟨u,rfl⟩
    apply funext; intro t
    by_cases h : t.val 0 = 0 <;> simp [rowFilter, notDeleted, all_nonzero, h, axisWedge_apply]
  · intro hv
    let ins (t : IncTuple k) (h : ∀ i, t.1 i ≠ 0) : IncTuple (k+1) := ⟨Fin.cons 0 t.1, Fin.strictMono_cons.mpr ⟨fun i => Fin.pos_iff_ne_zero.mpr (h i), t.2⟩⟩
    refine ⟨fun t => if h : ∀ i, t.1 i ≠ 0 then v (ins t h) else 0, ?_⟩
    ext t
    rw [axisWedge_apply]
    by_cases h : t.1 0 = 0
    · have hp : ∀ i, (dropFirst t).val i ≠ 0 := fun i => ne_of_gt (h ▸ t.2 (Fin.succ_pos i))
      have hi : ins (dropFirst t) hp = t := by apply Subtype.ext; funext j; refine Fin.cases ?_ (fun _ => ?_) j <;> simp [ins,dropFirst,h]
      simp [h,hp,hi]
    · have H := congrFun (LinearMap.mem_ker.mp hv) t
      simpa [rowFilter, notDeleted, all_nonzero, h] using H.symm
private abbrev delIndex (k : ℕ) := {t : IncTuple k // ∀ j, t.val j ≠ 0}
private def delEquiv (k : ℕ) : delIndex k ≃ {t : Fin k → Fin 111 // StrictMono t} where
  toFun t := ⟨fun j => (t.val.val j).pred (t.2 j), by intro i j h; apply Fin.succ_lt_succ_iff.mp; simpa using t.val.2 h⟩
  invFun t := ⟨⟨fun j => (t.val j).succ, Fin.strictMono_succ.comp t.2⟩,fun j => Fin.succ_ne_zero _⟩
  left_inv t := by apply Subtype.ext; apply Subtype.ext; funext j; exact Fin.succ_pred (t.1.1 j) (t.2 j)
  right_inv t := by apply Subtype.ext; funext j; simp
private def restrictRows (k : ℕ) : CF k →ₗ[ℂ] (delIndex k → ℂ) where
  toFun u t := u t.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
private lemma restrict_surj (k : ℕ) : Function.Surjective (restrictRows k) := by
  classical
  intro u
  exact ⟨fun t => if h : ∀ j, t.val j ≠ 0 then u ⟨t,h⟩ else 0, funext fun t => dite_eq_left t.2⟩
private lemma filter_kernel (k : ℕ) : LinearMap.ker (rowFilter (notDeleted (k:=k) true)) = LinearMap.ker (restrictRows k) := by
  classical
  ext u
  constructor
  · intro h; apply funext; intro t
    have H := congrFun (LinearMap.mem_ker.mp h) t.val
    simpa [rowFilter,notDeleted,t.property,restrictRows] using H
  · intro h; apply funext; intro t
    by_cases H : ∀ j, t.1 j ≠ 0
    · have hi : u t = 0 := congrFun (LinearMap.mem_ker.mp h) (⟨t,H⟩ : delIndex k)
      simpa [rowFilter,notDeleted,H] using hi
    · simp [rowFilter,notDeleted,H]
private lemma rank_restrict (k : ℕ) : Module.finrank ℂ (LinearMap.range (restrictRows k)) = Nat.choose 111 k := by
  classical
  rw [LinearMap.range_eq_top.mpr (restrict_surj _), finrank_top, Module.finrank_pi, Fintype.card_congr (delEquiv k), Fintype.card_congr (axisTupleSetEquiv (k:=k) (n:=111)), Fintype.card_finset_len, Fintype.card_fin]
private theorem calcAxis {U W : Type} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U] [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] (S A : Submodule ℂ U) (P : U →ₗ[ℂ] W) (h : A = ker P) : finrank ℂ ↥(S ⊔ A) - finrank ℂ S = (finrank ℂ U - finrank ℂ S) - (finrank ℂ (range P) - finrank ℂ (S.map P)) := by
  subst A
  have h0 := P.finrank_range_add_finrank_ker
  have h1 := (P.domRestrict S).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict, ← Submodule.finrank_map_subtype_eq S, Submodule.map_comap_subtype] at h1
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq S (ker P)
  have h3 := Submodule.finrank_le (S ⊔ ker P)
  omega
lemma ideal_full (s : Bool) (k : ℕ) : idealDim s k false = finrank ℂ (splitIdeal s k) := by
  have h : rowFilter (notDeleted (k:=k) false) = LinearMap.id := by ext u t; simp [rowFilter,notDeleted]
  unfold idealDim; rw [h,Submodule.map_id]
theorem axis_cokernel (k : ℕ) : splitRank k (axis 0) = (Nat.choose 112 (k+1) - idealDim false (k+1) false) - (Nat.choose 111 (k+1) - idealDim false (k+1) true) := by
  let P := rowFilter (notDeleted (k:=k+1) true)
  have h := calcAxis (splitIdeal false (k+1)) (range (cwedge k (axis 0))) P (range_axis k)
  have h1 := P.finrank_range_add_finrank_ker
  have h2 := (restrictRows (k+1)).finrank_range_add_finrank_ker
  have hk : ker P = ker (restrictRows (k+1)) := filter_kernel _
  rw [hk] at h1
  have hP : finrank ℂ (range P) = Nat.choose 111 (k+1) := (Nat.add_right_cancel (h1.trans h2.symm)).trans (rank_restrict _)
  have ham : finrank ℂ (CF (k+1)) = Nat.choose 112 (k+1) := by rw [Module.finrank_pi,Fintype.card_congr (axisTupleSetEquiv (n:=112) (k:=k+1)),Fintype.card_finset_len,Fintype.card_fin]
  rw [ideal_full]
  simpa only [splitRank, ham, hP, idealDim, P] using h
end
end E8E7Sp1InstantonComplex
