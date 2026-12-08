import Lemmas.WalshQuarticNumericCheckpoint
namespace Spin10InstantonComplex.WQ
open SparseRank
abbrev vr (x : C) := value ℚ x
theorem rank_pivot {A : Type} (p : C) (i : Nat) (xs : List A) (f g : A → C) (hp : vr p i ≠ 0)
 (hz : ∀ x ∈ xs, vr (g x) i = 0) (hc : ∀ x ∈ xs, ∃ s t : ℚ, s ≠ 0 ∧ vr (g x) = s • vr (f x) + t • vr p) : rank (p::xs.map f) = rank (xs.map g) + 1 := by
 let T := span ℚ (xs.map g)
 have hbefore := mem_span ℚ (List.mem_cons_self (a := p) (l := xs.map f))
 have hafter := mem_span ℚ (List.mem_cons_self (a := p) (l := xs.map g))
 have eqs : span ℚ (p::xs.map f) = span ℚ (p::xs.map g) := by
  apply le_antisymm <;> apply (span_le_iff ℚ).mpr <;> intro x hx
  · rcases List.mem_cons.mp hx with rfl|hx
    · exact hafter
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    obtain ⟨s,t,hs,h⟩ := hc y hy
    have H := mem_span ℚ (List.mem_cons_of_mem p (List.mem_map_of_mem (f := g) hy))
    rw [show value ℚ (g y) = _ from h] at H
    exact (Submodule.smul_mem_iff _ hs).mp ((Submodule.add_mem_iff_left _ (Submodule.smul_mem _ t hafter)).mp H)
  · rcases List.mem_cons.mp hx with rfl|hx
    · exact hbefore
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    obtain ⟨s,t,hs,h⟩ := hc y hy
    rw [show value ℚ (g y) = _ from h]
    exact Submodule.add_mem _ (Submodule.smul_mem _ s (mem_span ℚ (List.mem_cons_of_mem _ (List.mem_map_of_mem (f:=f) hy)))) (Submodule.smul_mem _ t hbefore)
 have vanish : T ≤ (LinearMap.proj (R:=ℚ) (φ := fun _ : Nat => ℚ) i).ker := by
   apply (span_le_iff ℚ).mpr; intro z hz'; obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz'; exact hz x hx
 have hn : vr p ∉ T := fun h => hp (vanish h)
 have hn0 : vr p ≠ 0 := fun h => hn (h ▸ T.zero_mem)
 have hd := (Submodule.disjoint_span_singleton' hn0).mpr hn
 let : Module.Finite ℚ T := span_finite ℚ _
 have hh := Submodule.finrank_sup_add_finrank_inf_eq T (Submodule.span ℚ {vr p}); rw [hd.eq_bot,finrank_span_singleton hn0] at hh
 rw [← rank_sound_keys ℚ,← rank_sound_keys ℚ,eqs,span_cons]; simpa [T] using hh
theorem rank_perm {xs ys : List C} (h : xs.Perm ys) : rank xs = rank ys := by
 have H : span ℚ xs = span ℚ ys := by
  apply le_antisymm <;> apply (span_le_iff ℚ).mpr <;> intro x hx
  · exact mem_span ℚ (h.mem_iff.mp hx)
  · exact mem_span ℚ (h.mem_iff.mpr hx)
 rw [← rank_sound_keys ℚ,← rank_sound_keys ℚ,H]
end Spin10InstantonComplex.WQ
