import Lemmas.QuarticWeightSum
import Lemmas.AxisSymmetry
namespace E7Spin12Sp1InstantonComplex
open AxisExterior
namespace QuarticWeyl
noncomputable section
def keeps (d : Bool) (w : Weight) (t : IncTuple 4) := quartic_row_wt t = w ∧ (d = false ∨ ∀ j, t.val j ≠ 0)
def mask (d : Bool) (w : Weight) : CF 4 →ₗ[ℂ] CF 4 := by
  classical
  exact { toFun := fun v t => if keeps d w t then v t else 0
          map_add' := by intro x y; funext t; by_cases h : keeps d w t <;> simp [h]
          map_smul' := by intro c x; funext t; by_cases h : keeps d w t <;> simp [h] }
private theorem colMask (d : Bool) (w : Weight) (p : QIx) : mask d w (qCol false p) = if srcWt p = w then qCol d p else 0 := by
  funext t
  by_cases hn : qCol false p t = 0
  · cases d <;> by_cases hw : srcWt p = w <;> simp [mask,keeps,hw,qCol,erase] at hn ⊢ <;> simp [hn]
  · have h := quartic_column_weight false p t hn
    cases d <;> by_cases hw : srcWt p = w <;> simp [mask,keeps,h,hw,qCol,erase] <;> split_ifs <;> simp_all
private theorem blockMask (d : Bool) (w : Weight) : C4a.map (mask d w) = qBlock d w := by
  have h : C4a = Submodule.span ℂ (Set.range (qCol false)) := quartic_coord_span false
  rw [h,Submodule.map_span]; apply le_antisymm
  · apply Submodule.span_le.mpr; rintro _ ⟨_,⟨p,rfl⟩,rfl⟩
    rw [colMask]; split_ifs with hp
    · exact Submodule.subset_span ⟨p,hp,rfl⟩
    · exact Submodule.zero_mem _
  · apply Submodule.span_le.mpr; rintro _ ⟨p,hp,rfl⟩; change srcWt p = w at hp
    exact Submodule.subset_span ⟨_,⟨p,rfl⟩,by rw [colMask,ite_eq_left hp]⟩
noncomputable def sorted {k} (p : Equiv.Perm (Fin 64)) (t : IncTuple k) : IncTuple k :=
  let f := p ∘ t.val
  ⟨f ∘ Tuple.sort f, (Tuple.monotone_sort f).strictMono_of_injective ((p.injective.comp t.property.injective).comp (Tuple.sort f).injective)⟩
private theorem pulled {k} (p : Equiv.Perm (Fin 64)) (e : CV ≃ₗ[ℂ] CV) (s : Fin 64 → ℂ) (hs : ∀ i, e (cb i) = s i • cb (p i)) (t : IncTuple k) : ∃ c : ℂ, ∀ v : CF k, cpull e k v t = c * v (sorted p t) := by
  let f := p ∘ t.val; let a := Tuple.sort f
  refine ⟨(∏ i, s (t.val i)) * ((Equiv.Perm.sign a.symm : ℤˣ) : ℤ),?_⟩
  intro v; rw [cpull_apply]; simp_rw [hs]; rw [AlternatingMap.map_smul_univ]
  have he : (fun i => cb (p (t.val i))) = (cb ∘ (sorted p t).val) ∘ a.symm := by
    funext j; change cb (f j) = cb (f (a (a.symm j))); rw [a.apply_symm_apply]
  rw [he,AlternatingMap.map_perm,cfAlt_apply]; simp [Units.smul_def,zsmul_eq_mul,mul_assoc,smul_eq_mul]
theorem rank_step (d : Bool) (w : Weight) (p : Equiv.Perm (Fin 64)) (e : CV ≃ₗ[ℂ] CV) (s : Fin 64 → ℂ) (hs : ∀ i, e (cb i) = s i • cb (p i)) (stable : C2a.map (cpull e 2).toLinearMap = C2a) (A : Weight →+ Weight) (hinj : Function.Injective A) (ha : ∀ i, vecWt (p i) = A (vecWt i)) (hd : d = true → p 0 = 0) : Module.finrank ℂ (qBlock d (A w)) = Module.finrank ℂ (qBlock d w) := by
  classical
  let E := cpull e 4
  have hb : C4a.map E.toLinearMap = C4a := by rw [C4a,cpull_succ,C3a,cpull_succ,stable]
  have ht (t : IncTuple 4) : quartic_row_wt (sorted p t) = A (quartic_row_wt t) := by
    let a := Tuple.sort (p ∘ t.val)
    have he := Equiv.sum_comp a (fun j => vecWt (p (t.val j)))
    have H (t : IncTuple 4) : quartic_row_wt t = ∑ j, vecWt (t.val j) := by funext u; simp [quartic_row_wt,Finset.sum_apply]
    rw [H,H,map_sum]; simp_rw [←ha]; exact he
  have hk (t : IncTuple 4) : keeps d (A w) (sorted p t) ↔ keeps d w t := by
    unfold keeps; rw [ht,hinj.eq_iff]; cases d
    · simp
    · have hp := hd rfl
      let a := Tuple.sort (p ∘ t.val)
      have H : (∀ j, (sorted p t).val j ≠ 0) ↔ (∀ j, t.val j ≠ 0) := by
        change (∀ j, p (t.val (a j)) ≠ 0) ↔ _
        have hit (x : Fin 64) : p x = 0 ↔ x = 0 := ⟨fun h => p.injective (h.trans hp.symm),fun h => h ▸ hp⟩
        exact (forall_congr' (fun j => (hit (t.val (a j))).not)).trans (a.surjective.forall (p:=fun j => t.val j ≠ 0)).symm
      rw [H]
  have comm (v : CF 4) : E (mask d (A w) v) = mask d w (E v) := by
    funext t; obtain ⟨c,hc⟩ := pulled p e s hs t
    change cpull e 4 (mask d (A w) v) t = (if keeps d w t then cpull e 4 v t else 0)
    rw [hc,hc]; change c * (if keeps d (A w) (sorted p t) then _ else _) = _; rw [hk]; split <;> simp
  have hm : (qBlock d (A w)).map E.toLinearMap = qBlock d w := by
    rw [←blockMask,←blockMask]; ext x; constructor
    · rintro ⟨_,⟨a,ha,rfl⟩,rfl⟩; refine ⟨E a,?_,(comm a).symm⟩
      rw [←hb]; exact Submodule.mem_map_of_mem ha
    · rintro ⟨a,ha,rfl⟩; rw [←hb] at ha; obtain ⟨b,hb',rfl⟩ := ha
      exact ⟨_,⟨b,hb',rfl⟩,comm b⟩
  rw [←hm,E.finrank_map_eq]
end
end QuarticWeyl
end E7Spin12Sp1InstantonComplex
