import Lemmas.AxisSymmetry
import Lemmas.QuarticExactWeight
namespace E6Su6Sp1InstantonComplex.QuarticOrbit
open RankSlice RankExterior
open private base from Lemmas.AxisSymmetry
open private injA from Lemmas.AxisAction
noncomputable def sortedAxis {k} (q : Fin 3) (t : IncTuple k) : IncTuple k :=
  let f := axisPerm q ∘ t.val
  ⟨f ∘ Tuple.sort f, (Tuple.monotone_sort f).strictMono_of_injective (((show Function.Injective (axisPerm q) from fun _ _ h => injA q _ _ h).comp t.property.injective).comp (Tuple.sort f).injective)⟩
private theorem pulled {k} (q : Fin 3) (t : IncTuple k) : ∃ c : ℂ, ∀ a : CF k, cpull (axisE q) k a t = c * a (sortedAxis q t) := by
  let f := axisPerm q ∘ t.val
  let e := Tuple.sort f
  refine ⟨(∏ i, (axisSign q (t.val i) : ℂ)) * ((Equiv.Perm.sign e.symm : ℤˣ) : ℤ),?_⟩
  intro a
  rw [cpull_apply]; simp_rw [axis_basis]; rw [AlternatingMap.map_smul_univ]
  have he : (fun i => cb (axisPerm q (t.val i))) = (cb ∘ (sortedAxis q t).val) ∘ e.symm := by
    funext j; change cb (f j) = cb (f (e (e.symm j))); rw [e.apply_symm_apply]
  rw [he,AlternatingMap.map_perm,cfAlt_apply]; simp [Units.smul_def, zsmul_eq_mul, mul_assoc,smul_eq_mul]
def mask {k} (P : IncTuple k → Prop) [DecidablePred P] : CF k →ₗ[ℂ] CF k where
  toFun a t := if P t then a t else 0
  map_add' a b := by ext t; by_cases h : P t <;> simp [h]
  map_smul' c a := by ext t; by_cases h : P t <;> simp [h]
noncomputable def cut (P : IncTuple 4 → Prop) : Submodule ℂ (CF 4) := by classical exact C4a.map (mask P)
private theorem invariant (q : Fin 3) : C4a.map (cpull (axisE q) 4).toLinearMap = C4a := by rw [C4a,cpull_succ,C3a,cpull_succ,base]
theorem cut_step (q : Fin 3) (P Q : IncTuple 4 → Prop) (h : ∀ t, Q t ↔ P (sortedAxis q t)) : Module.finrank ℂ (cut P) = Module.finrank ℂ (cut Q) := by
  classical
  let E := cpull (axisE q) 4
  have comm (a : CF 4) : E (mask P a) = mask Q (E a) := by
    funext t; obtain ⟨c,hc⟩ := pulled q t; change cpull (axisE q) 4 (mask P a) t = (if Q t then cpull (axisE q) 4 a t else 0)
    rw [hc,hc]; change c * (if P (sortedAxis q t) then _ else _) = _; rw [←h]; split <;> simp
  have hm : (cut P).map E.toLinearMap = cut Q := by
    ext x; constructor
    · rintro ⟨_,⟨a,ha,rfl⟩,rfl⟩; refine ⟨E a,?_,(comm a).symm⟩
      rw [←invariant q]; exact Submodule.mem_map_of_mem ha
    · rintro ⟨a,ha,rfl⟩; rw [←invariant q] at ha; obtain ⟨b,hb,rfl⟩ := ha
      exact ⟨mask P b,⟨b,hb,rfl⟩,comm b⟩
  rw [←hm,E.finrank_map_eq]
end E6Su6Sp1InstantonComplex.QuarticOrbit
