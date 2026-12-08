import Lemmas.WalshGenerators
namespace Spin10InstantonComplex
noncomputable section
def weightSlot (a : Fin 32) : ℕ := (if 16 ≤ a.val then 32768 else 0) + ∑ p : Fin 5, if splitWeight a p then 8^p.val else 0
def weightRef (g : WG) := ((List.finRange 32).find? fun c => decide (16 ≤ c.val ∧ wCoeff g c ≠ 0)).getD 16
def weightBase (g : WG) := weightSlot ((delWord g (weightRef g)).1) + weightSlot (weightRef g)
set_option maxHeartbeats 8500000 in
set_option maxRecDepth 8192 in
private theorem weightBase_support : ∀ (g : WG) (c : Fin 32), 16 ≤ c.val → wCoeff g c ≠ 0 → weightSlot (delWord g c).1 + weightSlot c = weightBase g := by decide +kernel
def weightRow {k : ℕ} (t : IncTuple k) := ∑ i, weightSlot (t.val i)
def weightTail : (n : ℕ) → tailIdx n → ℕ
  | 0,g => weightBase g
  | n+1,(a,g) => weightSlot a + weightTail n g
def walshZ : (n : ℕ) → tailIdx n → IncTuple (n+2) → ℤ
  | 0,g => wBaseZ g
  | n+1,(a,g) => wedgeZ (n+2) a (walshZ n g)
theorem weightRow_support (n : ℕ) (g : tailIdx n) (t : IncTuple (n+2)) (h : walshZ n g t ≠ 0) : weightRow t = weightTail n g := by
  induction n with
  | zero =>
    change wBaseZ g t ≠ 0 at h; unfold wBaseZ at h
    split at h
    next hw =>
      change (∑ i : Fin 2, weightSlot (t.val i)) = weightBase g
      rw [Fin.sum_univ_two,hw.2]; exact weightBase_support g _ hw.1 h
    next => contradiction
  | succ n ih =>
    rcases g with ⟨a,g⟩
    obtain ⟨j,_,hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero (show wedgeZ (n+2) a (walshZ n g) t ≠ 0 from h)
    let u : IncTuple (n+2) := ⟨t.val ∘ j.succAbove,t.2.comp (Fin.strictMono_succAbove j)⟩
    have he : a = t.val j := by by_contra hn; simp [hn] at hj
    have hu : walshZ n g u ≠ 0 := by intro hz; exact hj (mul_eq_zero_of_right _ hz)
    exact (Fin.sum_univ_succAbove (fun i => weightSlot (t.val i)) j).trans (congrArg₂ (·+·) (congrArg weightSlot he.symm) (ih g u hu))
def wTailC (n : ℕ) (g : tailIdx n) : CF (n+2) := fun t => (walshZ n g t : ℂ)
theorem walsh_tail_spans (n : ℕ) : splitTail n = Submodule.span ℂ (Set.range (wTailC n)) := by
  induction n with
  | zero => exact walsh_span.symm
  | succ n ih =>
    let T := Submodule.span ℂ (Set.range (wTailC (n+1)))
    have we (a : Fin 32) (g : tailIdx n) : wTailC (n+1) (a,g) = cwedge (n+2) (axis a) (wTailC n g) := funext (wedgeZ_cast (n+2) a (walshZ n g))
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro v ⟨x,w,hw,rfl⟩; rw [ih] at hw
      have hb (g : tailIdx n) : cwedge (n+2) x (wTailC n g) ∈ T := by
        let L := cwedgeFirst (n+2) (wTailC n g)
        change L x ∈ T
        rw [← (Pi.basisFun ℂ (Fin 32)).sum_repr x,map_sum]
        apply T.sum_mem; intro i _; rw [map_smul]; apply T.smul_mem
        exact Submodule.subset_span ⟨(i,g),by simp [L,cwedgeFirst,axis,we]⟩
      exact (Submodule.span_le.mpr (by rintro _ ⟨g,rfl⟩; exact hb g) : Submodule.span ℂ (Set.range (wTailC n)) ≤ T.comap (cwedge (n+2) x)) hw
    · apply Submodule.span_le.mpr; rintro _ ⟨⟨a,g⟩,rfl⟩; rw [we]; exact Submodule.subset_span ⟨_,_,ih ▸ Submodule.subset_span (Set.mem_range_self g),rfl⟩
end
end Spin10InstantonComplex
