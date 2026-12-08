import Lemmas.SplitDefs
import Lemmas.CoordDims
namespace E6Su6Sp1InstantonComplex
abbrev hasI {k : ℕ} (i : Fin 40) (t : IncTuple k) := ∃ j, t.val j = i
def delT {k : ℕ} (t : IncTuple (k+1)) (j : Fin (k+1)) : IncTuple k := ⟨t.val ∘ j.succAbove,t.property.comp (Fin.strictMono_succAbove _)⟩
private lemma delSet {k : ℕ} (t : IncTuple (k+1)) (j : Fin (k+1)) : Set.range (delT t j).val = Set.range t.val \ {t.val j} := by
  ext a; constructor
  · rintro ⟨b,rfl⟩; exact ⟨⟨j.succAbove b,rfl⟩,fun h => j.succAbove_ne b (t.property.injective h)⟩
  · rintro ⟨⟨b,rfl⟩,hb⟩; have hbj : b ≠ j := fun h => hb (congrArg t.val h)
    obtain ⟨l,hl⟩ := Fin.exists_succAbove_eq hbj
    exact ⟨l,congrArg t.val hl⟩
abbrev HasT (i : Fin 40) (k : ℕ) := {t : IncTuple (k+1) // hasI i t}
abbrev MissT (i : Fin 40) (k : ℕ) := {t : IncTuple k // ¬hasI i t}
private noncomputable def dropI {i : Fin 40} {k : ℕ} (t : HasT i k) : MissT i k :=
  ⟨delT t.val t.property.choose,by
    intro h
    have hh : i ∈ Set.range (delT t.val t.property.choose).val := h
    rw [delSet,t.property.choose_spec] at hh
    exact hh.2 rfl⟩
private lemma drop_bij (i : Fin 40) (k : ℕ) : Function.Bijective (dropI (i:=i) (k:=k)) := by
  classical
  constructor
  · intro a b hab
    have h₁ := congrArg (fun t : MissT i k => Set.range t.val.val) hab
    change Set.range (delT a.val a.property.choose).val = Set.range (delT b.val b.property.choose).val at h₁
    rw [delSet,delSet,a.property.choose_spec,b.property.choose_spec] at h₁
    apply Subtype.ext; apply Subtype.ext; apply a.val.property.eq_of_range_eq b.val.property
    have ha : i ∈ Set.range a.val.val := a.property
    have hb : i ∈ Set.range b.val.val := b.property
    ext j; by_cases h : j=i
    · subst j; exact iff_of_true ha hb
    · have h' := Set.ext_iff.mp h₁ j; simpa [h] using h'
  · intro a
    let s := (tupleSetEquiv 40 k a.val).val
    have hs : s.card = k := (tupleSetEquiv 40 k a.val).property
    have hcoe : (s : Set (Fin 40)) = Set.range a.val.val := by ext j; simp [s,tupleSetEquiv]
    have hn : i ∉ s := by intro h; apply a.property; change i ∈ Set.range a.val.val; rwa [←hcoe]
    let t := (tupleSetEquiv 40 (k+1)).symm ⟨insert i s,by simp [hn,hs]⟩
    have htr : Set.range t.val = insert i (s : Set (Fin 40)) := by
      change Set.range (fun j => (insert i s).orderEmbOfFin _ j) = _
      rw [Finset.range_orderEmbOfFin]; simp
    have ht : hasI i t := by change i ∈ Set.range t.val; rw [htr]; simp
    refine ⟨⟨t,ht⟩,?_⟩
    apply Subtype.ext; apply Subtype.ext; apply (delT t ht.choose).property.eq_of_range_eq a.val.property
    rw [delSet,ht.choose_spec,htr,←hcoe]; ext j; simp; grind
theorem deletion_equiv (i : Fin 40) (k : ℕ) : ∃ e : HasT i k ≃ MissT i k, ∀ t, (e t).val = delT t.val t.property.choose := ⟨Equiv.ofBijective _ (drop_bij i k),fun _ => rfl⟩
private theorem at_hit {k : ℕ} {i : Fin 40} (a : CF k) (t : IncTuple (k+1)) (h : hasI i t) : (cwedge (Pi.single i (1:ℂ)) a) t = (-1:ℂ)^(h.choose:ℕ) * a (delT t h.choose) := by
  classical
  change (∑ j : Fin (k+1), (-1:ℂ)^(j:ℕ) * (Pi.single i (1:ℂ) : Fin 40 → ℂ) (t.val j) * a (delT t j)) = _
  rw [Finset.sum_eq_single_of_mem h.choose (Finset.mem_univ _)]
  · simp [h.choose_spec]
  · intro b _ hb; have hh : t.val b ≠ i := fun e => hb (t.property.injective (e.trans h.choose_spec.symm)); simp [Pi.single_eq_of_ne hh]
private theorem at_miss {k : ℕ} {i : Fin 40} (a : CF k) (t : IncTuple (k+1)) (h : ¬hasI i t) : (cwedge (Pi.single i (1:ℂ)) a) t = 0 := by
  change (∑ j : Fin (k+1), _ * _ * _) = 0
  apply Finset.sum_eq_zero; intro j _
  have hj : t.val j ≠ i := fun he => h ⟨j,he⟩
  simp [Pi.single_eq_of_ne hj]
theorem wedge_range_erase (i : Fin 40) (k : ℕ) : LinearMap.range (cwedge (k:=k) (Pi.single i 1)) = LinearMap.ker (erase (k:=k+1) i) := by
  classical
  obtain ⟨e,he⟩ := deletion_equiv i k
  ext b; constructor
  · rintro ⟨a,rfl⟩; change erase i (cwedge _ a) = 0; ext t
    by_cases h : hasI i t
    · simp [erase,hasI] at h ⊢; simp [h]
    · change (if hasI i t then 0 else (cwedge _ a) t) = 0
      simp only [h,ite_false]; exact at_miss _ _ h
  · intro hb
    let a : CF k := fun s => if hs : ¬hasI i s then
      let t := e.symm ⟨s,hs⟩; b t.val / (-1:ℂ)^(t.property.choose:ℕ) else 0
    refine ⟨a,?_⟩; ext t
    by_cases h : hasI i t
    · rw [at_hit a t h]
      let u : HasT i k := ⟨t,h⟩
      have ht := he u
      change (e u).val = delT t h.choose at ht
      rw [←ht]
      simp only [a, dite_eq_left (e u).property, Subtype.coe_eta,Equiv.symm_apply_apply]
      change (-1:ℂ)^(h.choose:ℕ) * (b t / (-1:ℂ)^(h.choose:ℕ)) = b t
      field_simp
    · rw [at_miss a t h]; have h' := congrFun (LinearMap.mem_ker.mp hb) t
      change (if hasI i t then 0 else b t) = 0 at h'
      simpa only [h,ite_false] using h'.symm
private noncomputable def missTuple (i : Fin 40) (k : ℕ) : MissT i k ≃ {t : Fin k → Fin 39 // StrictMono t} where
  toFun t := ⟨fun j => i.succAboveOrderIso.symm ⟨t.val.val j,by simpa using (show t.val.val j ≠ i from fun h => t.property ⟨j,h⟩)⟩, fun _ _ h => i.succAboveOrderIso.symm.strictMono (t.val.property h)⟩
  invFun t := ⟨⟨i.succAbove ∘ t.val,(Fin.strictMono_succAbove i).comp t.property⟩,by rintro ⟨j,h⟩; exact i.succAbove_ne _ h⟩
  left_inv t := by apply Subtype.ext; apply Subtype.ext; funext j; exact congrArg Subtype.val (i.succAboveOrderIso.apply_symm_apply ⟨t.val.val j,by simpa using (show t.val.val j ≠ i from fun h => t.property ⟨j,h⟩)⟩)
  right_inv t := by apply Subtype.ext; funext j; exact i.succAboveOrderIso.symm_apply_apply (t.val j)
private noncomputable def eraseKerEquiv (i : Fin 40) (k : ℕ) : (erase (k:=k+1) i).ker ≃ₗ[ℂ] (HasT i k → ℂ) where
  toFun b t := b.val t.val
  invFun v := ⟨fun t => if h : hasI i t then v ⟨t,h⟩ else 0, by ext t; change (if hasI i t then 0 else (if h : hasI i t then _ else 0)) = 0; split <;> simp_all⟩
  left_inv b := by
    apply Subtype.ext; funext t; by_cases h : hasI i t
    · simp [h]
    · have hh := congrFun (LinearMap.mem_ker.mp b.property) t
      change (if hasI i t then 0 else b.val t) = 0 at hh
      simp [h] at hh ⊢; exact hh.symm
  right_inv v := by funext t; simp [t.property]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
theorem erase_kernel_dim (i : Fin 40) (k : ℕ) : Module.finrank ℂ (LinearMap.ker (erase (k:=k+1) i)) = Nat.choose 39 k := by
  classical
  obtain ⟨e,_⟩ := deletion_equiv i k
  rw [(eraseKerEquiv i k).finrank_eq,Module.finrank_pi,Fintype.card_congr e,Fintype.card_congr (missTuple i k),Fintype.card_congr (tupleSetEquiv 39 k), Fintype.card_finset_len, Fintype.card_fin]
private lemma rankMapKer {V W : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [AddCommGroup W] [Module ℂ W] (S : Submodule ℂ V) (f : V →ₗ[ℂ] W) : Module.finrank ℂ (S.map f) + Module.finrank ℂ (S ⊓ f.ker : Submodule ℂ V) = Module.finrank ℂ S := by
  have h := (f.domRestrict S).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict,LinearMap.ker_domRestrict] at h
  have h' := (Submodule.equivMapOfInjective S.subtype S.subtype_injective (f.ker.comap S.subtype)).finrank_eq
  rw [Submodule.map_comap_subtype] at h'; omega
theorem hyperplane_rank {k : ℕ} (S : Submodule ℂ (CF (k+1))) (i : Fin 40) : cRank S (Pi.single i 1) + Module.finrank ℂ S = Nat.choose 39 k + Module.finrank ℂ (S.map (erase i)) := by
  have h₁ := rankMapKer (LinearMap.range (cwedge (k:=k) (Pi.single i (1:ℂ)))) S.mkQ
  have h₂ := rankMapKer S (erase (k:=k+1) i)
  rw [Submodule.ker_mkQ,wedge_range_erase,inf_comm] at h₁
  unfold cRank; rw [LinearMap.range_comp,wedge_range_erase]
  rw [erase_kernel_dim] at h₁
  omega
end E6Su6Sp1InstantonComplex
