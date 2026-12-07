import Lemmas.SWBlocks
import Lemmas.SWDensitySeparation
import Lemmas.SWSlotRange
import Lemmas.SWSlotMap
open SpectralWegner3Sqrt2
private theorem equalCoord {n L : ℕ} {G : SimpleGraph (Fin n)} {h : Fin L → ℕ} (M : SWModel G L h) {u v : Fin n} (e : (M.coord u).1 = (M.coord v).1) (f : (M.coord u).2.val = (M.coord v).2.val) : u=v := M.coord.injective (Sigma.ext e ((Fin.heq_ext_iff (by rw [e])).mpr f))
theorem swSlots {n L k p T : ℕ} {G : SimpleGraph (Fin n)} {h : Fin L → ℕ} (M : SWModel G L h) (hp : swPacked L h) (hl : 2*k+2 ≤ L) (hT : 1 ≤ T ∧ 2*T < k) (hh : ∀ i, min (h i) ((k-1)/2) ≤ T) (hd : L*(T+1) ≤ p*(2*T+4)) (_hv : p ≤ L) (ha : 1 ≤ swA L k T p ∧ swA L k T p ≤ p) : swOn (graphPower G k) (swKeep M k) (swF L (k+1) + swF p (swA L k T p)) := by
  classical
  have hL : 0 < L := by omega
  have hTP : T < p := by
    by_contra! hle
    have hb := Nat.mul_le_mul_right (2*T+4) hle
    have hc := Nat.mul_le_mul_right (T+1) (show 4*T+4 ≤ L by omega)
    nlinarith only [hb,hc,hd]
  let β : ℝ := p/L
  have hb : β*L=p := by dsimp [β]; field_simp
  have hβ : 0 ≤ β := by dsimp [β]; positivity
  have hden : (T:ℝ)+1 ≤ β*(2*T+4) := by
    have hL' : (0:ℝ) < L := by exact_mod_cast hL
    apply (mul_le_mul_iff_left₀ hL').mp
    have h' : (L:ℝ)*(T+1) ≤ (p:ℝ)*(2*T+4) := by exact_mod_cast hd
    calc
      _ = (L:ℝ)*(T+1) := by ring
      _ ≤ _ := h'
      _ = _ := by rw [← hb]; ring
  obtain ⟨f,fi,fmetric⟩ := swSlotMap (L:=L) hTP β hb hβ
  obtain ⟨b,bc⟩ := swCircularBlocks L (k+1) (by omega) (by omega)
  obtain ⟨e,ec⟩ := swCircularBlocks p (swA L k T p) ha.1 ha.2
  let root (u : Fin n) := (M.coord u).1
  let dep (u : Fin n) := (M.coord u).2.val
  have hie (v : Fin n) : dep v ≤ h (root v) := by have := (M.coord v).2.isLt; dsimp [dep,root]; omega
  have ht (v : ↥(swKeep M k)) : dep v ≤ T := by
    have := (Finset.mem_filter.mp v.property).2
    change 2*dep v < k at this
    have h := hh (root v)
    have := hie v
    omega
  refine ⟨fun v => finSumFinEquiv (if dep v = 0 then Sum.inl (b (root v)) else Sum.inr (e (f (root v) (dep v)))), ?_⟩
  intro u v huv eq
  have eq' := finSumFinEquiv.injective eq
  have dij := huv.2.2
  rw [M.dist] at dij
  change (if root u = root v then Nat.dist (dep u) (dep v) else dep u + dep v + swCirc L (root u).val (root v).val) ≤ k at dij
  by_cases hu : dep u = 0 <;> by_cases hv' : dep v = 0 <;> simp only [hu,hv',ite_true,ite_false,reduceCtorEq,Sum.inl.injEq,Sum.inr.injEq] at eq'
  · have ne : root u ≠ root v := fun h => huv.1 (equalCoord M h (hu.trans hv'.symm))
    rw [ite_eq_right ne,hu,hv'] at dij
    exact bc _ _ ne (by omega) eq'
  · have hup : 0 < dep u := by omega
    have hvp : 0 < dep v := by omega
    obtain ⟨upper,lower⟩ := fmetric (root u) (root v) (dep u) (dep v) hup hvp
    apply ec _ _ _ _ eq'
    · intro he
      by_cases hroot : root u = root v
      · have he' : f (root u) (dep u) = f (root u) (dep v) := he.trans (by rw [hroot])
        exact huv.1 (equalCoord M hroot (fi _ _ _ hup (ht u) hvp (ht v) he'))
      · have pu := hie u
        have pv := hie v
        have hpack := hp.2 (root u) (root v) hroot (by omega) (by omega)
        have hgap : dep u + dep v + 1 + (if 2 ≤ min (dep u) (dep v) then 1 else 0) ≤ swCirc L (root u).val (root v).val := by split at hpack <;> split <;> omega
        have sep := swDensitySeparation ⟨hup,ht u⟩ ⟨hvp,ht v⟩ hgap β hden
        have zero : swCirc p (f (root u) (dep u)).val (f (root v) (dep v)).val = 0 := by rw [he]; simp [swCirc]
        rw [zero, Nat.cast_zero,zero_add] at lower
        linarith only [sep,lower]
    · apply swSlotRange hL hT.2 ⟨hup,ht u⟩ ⟨hvp,ht v⟩ _ β hb hβ upper
      by_cases h : root u = root v
      · simp [h,swCirc]; have h1 := ht u; have h2 := ht v; omega
      · rw [ite_eq_right h] at dij; omega
