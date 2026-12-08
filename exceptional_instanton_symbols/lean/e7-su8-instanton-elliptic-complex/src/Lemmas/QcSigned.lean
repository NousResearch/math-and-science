import Lemmas.QcTransport
import Lemmas.AxisPull
import Mathlib.Data.Fin.Tuple.Sort
namespace E7Su8InstantonComplex
private def sorted {k} (f : Fin k → Fin 70) (hi : Function.Injective f) : IncTuple k := ⟨f ∘ Tuple.sort f,(Tuple.monotone_sort f).strictMono_of_injective (hi.comp (Tuple.sort f).injective)⟩
private lemma mono_value {k} (a : CF k) (t : IncTuple k) (f : Fin 70 → Fin 70) (hi : Function.Injective f) (s : Fin 70 → ℂ) (e : AxisV ≃ₗ[ℂ] AxisV) (he : ∀ i, e (AxisCb i) = s i • AxisCb (f i)) : AxisPull e k a t = (∏ j, s (t.val j)) • (Equiv.Perm.sign (Tuple.sort (f ∘ t.val)).symm • a (sorted (f ∘ t.val) (hi.comp t.property.injective))) := by
  rw [AxisPullApply]; simp_rw [he]; rw [AlternatingMap.map_smul_univ]; congr 1
  let u := sorted (f ∘ t.val) (hi.comp t.property.injective)
  have h := (AxisCfAlt k a).map_perm (AxisCb ∘ u.val) (Tuple.sort (f ∘ t.val)).symm
  rw [AxisCfApply] at h; convert h using 2; funext j; simp [u,sorted,Function.comp_def]
private theorem sorted_w (t : IncTuple 4) (f : Fin 70 → Fin 70) (hi : Function.Injective f) (π : Equiv.Perm (Fin 8)) (hp : ∀ i u, qcVar (f i) u = qcVar i (π u)) : qcRow (sorted (f ∘ t.val) (hi.comp t.property.injective)) = qcRow t ∘ π := by
  funext u; change (∑ l, qcVar (f (t.val ((Tuple.sort (f ∘ t.val)) l))) u) = _
  simp_rw [hp]; exact Equiv.sum_comp (Tuple.sort (f ∘ t.val)) (fun j => qcVar (t.val j) (π u))
private theorem qc_pull_proj (t : IncTuple 4) (a : CF 4) (f : Fin 70 → Fin 70) (hi : Function.Injective f) (s : Fin 70 → ℂ) (e : AxisV ≃ₗ[ℂ] AxisV) (he : ∀ i, e (AxisCb i) = s i • AxisCb (f i)) (π : Equiv.Perm (Fin 8)) (hp : ∀ i u, qcVar (f i) u = qcVar i (π u)) (w : QcWeight) : AxisPull e 4 (qcProj (w ∘ π) a) t = qcProj w (AxisPull e 4 a) t := by
  rw [mono_value _ _ f hi s e he]; let t' := sorted (f ∘ t.val) (hi.comp t.property.injective)
  have h : qcRow t' = w ∘ π ↔ qcRow t = w := by
    rw [sorted_w t f hi π hp]; constructor
    · intro he; funext u; obtain ⟨v,rfl⟩ := π.surjective u; exact congrFun he v
    · rintro he; rw [he]
  change (∏ j, s (t.val j)) • (_ • (if qcRow t' = w ∘ π then a t' else 0)) = if qcRow t = w then _ else 0
  by_cases hw : qcRow t = w
  · rw [ite_eq_left (h.mpr hw),ite_eq_left hw]; exact (mono_value _ _ f hi s e he).symm
  · simp [hw,mt h.mp hw]
theorem qc_signed_transport (d : Bool) (f : Fin 70 → Fin 70) (hi : Function.Injective f) (s : Fin 70 → ℂ) (e : AxisV ≃ₗ[ℂ] AxisV) (he : ∀ i, e (AxisCb i) = s i • AxisCb (f i)) (π : Equiv.Perm (Fin 8)) (hp : ∀ i u, qcVar (f i) u = qcVar i (π u)) (hs : (qcSpace d).map (AxisPull e 4).toLinearMap = qcSpace d) (w : QcWeight) : Module.finrank ℂ (qcBlock d (w ∘ π)) = Module.finrank ℂ (qcBlock d w) := by
  apply qc_block_transport _ _ hs; apply LinearMap.ext; intro a; funext t; exact qc_pull_proj t a f hi s e he π hp w
end E7Su8InstantonComplex
