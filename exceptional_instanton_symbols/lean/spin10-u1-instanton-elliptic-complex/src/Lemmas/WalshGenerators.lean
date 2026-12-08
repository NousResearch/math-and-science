import Lemmas.DeletedBlocks
namespace Spin10InstantonComplex
abbrev WG := SG
def wOff : WG → Bool | none => false | some p => decide (p.val.1.val / 2 < p.val.2.val / 2)
def wParity : WG → Nat | none => 0 | some p => 2*(p.val.1.val%2) + p.val.2.val%2
def wVariant (g : WG) (j : Fin 4) : SG := match g with
  | none => none
  | some p => if h : p.val.1.val / 2 < p.val.2.val / 2 then
    some ⟨(⟨2*(p.val.1.val/2)+j.val/2,by omega⟩,⟨2*(p.val.2.val/2)+j.val%2,by omega⟩),show 2*(p.val.1.val/2)+j.val/2 < 2*(p.val.2.val/2)+j.val%2 by omega⟩ else some p
def wBits (g : WG) (c : Fin 32) : Nat := match g with
  | none => 0
  | some p => let b := evenBit5 ⟨c.val%16,by omega⟩; 2*((b >>> (p.val.1.val/2))%2) + ((b >>> (p.val.2.val/2))%2)
def wCoeff (g : WG) (c : Fin 32) : ℤ := if wOff g then if wBits g c = wParity g then (delWord (wVariant g 0) c).2 else 0 else (delWord g c).2
def wChi (g : WG) (j : Fin 4) : ℤ := if wOff g && ((popcount5 (wParity g &&& j.val))%2 == 1) then -1 else 1
def wInv (g : WG) (j : Fin 4) : ℤ := (if wOff g then 4 else 1) * wChi g j
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
private theorem wsame : ∀ (g : WG) (c : Fin 32) (j : Fin 4), (delWord (wVariant g j) c).1 = (delWord g c).1 := by decide +kernel
private theorem wround : ∀ (g : WG) (c : Fin 32), (∑ j : Fin 4, wChi g j * (delWord (wVariant g j) c).2) = 4*wCoeff g c ∧ (∑ j : Fin 4, wInv g j * wCoeff (wVariant g j) c) = 4*(delWord g c).2 := by decide +kernel
def wAt (g : WG) (r c : Fin 32) : Prop := 16 ≤ c.val ∧ r = (delWord g c).1
instance (g r c) : Decidable (wAt g r c) := inferInstanceAs (Decidable (_ ∧ _))
def wBaseZ (g : WG) (t : IncTuple 2) : ℤ := if wAt g (t.val 0) (t.val 1) then wCoeff g (t.val 1) else 0
private theorem wRaw (g : WG) (t : IncTuple 2) : baseZ g t = if wAt g (t.val 0) (t.val 1) then (delWord g (t.val 1)).2 else 0 := by
  have hb : baseZ g t = delEntry g (t.val 0) (t.val 1) := by exact_mod_cast (baseZ_cast g t).trans (delEntry_base g t).symm
  rw [hb]; generalize hr : t.val 0 = r; generalize hc : t.val 1 = c
  have hlt : r < c := hr ▸ hc ▸ t.2 (by decide : (0:Fin 2)<1)
  by_cases h : c.val < 16
  · have hm := (delMate_props g c).2.2.2.2 h
    have he : r ≠ delMate g c := by intro e; have he' := congrArg Fin.val e; omega
    simp only [delEntry,ite_eq_right he]; rw [ite_eq_right (fun hw => (not_le_of_gt h) hw.1)]
  · simp only [delEntry,delMate,delCoef,ite_eq_right h,wAt,not_lt.mp h,true_and]
private theorem wRawPair (g : WG) (t : IncTuple 2) : (∑ j : Fin 4, wChi g j * baseZ (wVariant g j) t) = 4*wBaseZ g t ∧ (∑ j : Fin 4, wInv g j * wBaseZ (wVariant g j) t) = 4*baseZ g t := by
  have H (j : Fin 4) : wAt (wVariant g j) (t.val 0) (t.val 1) ↔ wAt g (t.val 0) (t.val 1) := by simp only [wAt,wsame]
  simp only [wRaw,wBaseZ, H]
  split_ifs with h
  · exact wround _ _
  · simp
def wColumn (g : WG) : CF 2 := fun t => (wBaseZ g t : ℂ)
private theorem wSpanLE (U W : WG → CF 2) (C : WG → Fin 4 → ℤ) (h : ∀ g, (∑ j, (C g j : ℂ) • U (wVariant g j)) = (4:ℂ) • W g) : Submodule.span ℂ (Set.range W) ≤ Submodule.span ℂ (Set.range U) := by
  let S := Submodule.span ℂ (Set.range U)
  apply Submodule.span_le.mpr; rintro _ ⟨g,rfl⟩
  have he : (4:ℂ) • W g ∈ S := h g ▸ S.sum_mem (fun j _ => S.smul_mem _ (Submodule.subset_span (Set.mem_range_self (wVariant g j))))
  exact (S.smul_mem_iff (by norm_num : (4:ℂ) ≠ 0)).mp he
theorem walsh_span : Submodule.span ℂ (Set.range wColumn) = splitTwo := by
  have hs : splitTwo = Submodule.span ℂ (Set.range splitColumn) := splitTail_span_columns 0
  rw [hs]; apply le_antisymm
  · apply wSpanLE _ _ wChi; intro g; funext t
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,← baseZ_cast,wColumn]
    exact_mod_cast (wRawPair g t).1
  · apply wSpanLE _ _ wInv; intro g; funext t
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,← baseZ_cast,wColumn]
    exact_mod_cast (wRawPair g t).2
end Spin10InstantonComplex
