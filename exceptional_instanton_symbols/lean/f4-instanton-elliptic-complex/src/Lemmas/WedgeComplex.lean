import Lemmas.AlbertCore
namespace F4InstantonComplex
private def nilT : IncTuple 0 := ⟨Fin.elim0, fun i => i.elim0⟩
private def oneT (i : Fin 26) : IncTuple 1 := ⟨fun _ => i, fun a b h => False.elim (by omega)⟩
private def del {k} (t : IncTuple (k+1)) (j : Fin (k+1)) : IncTuple k := ⟨t.1 ∘ j.succAbove, t.2.comp (Fin.strictMono_succAbove j)⟩
private lemma wval {k} (ξ : V) (w : Form k) (t : IncTuple (k+1)) : wedge1 ξ w t = ∑ j : Fin (k+1), (-1:ℝ)^(j:ℕ) * ξ (t.1 j) * w (del t j) := rfl
private lemma dnil (t : IncTuple 1) (j : Fin 1) : del t j = nilT := Subtype.ext (funext fun i => i.elim0)
private lemma done (t : IncTuple 2) (j : Fin 2) : del t j = oneT (t.1 (j.succAbove 0)) := by
  apply Subtype.ext
  funext i
  fin_cases i
  rfl
private lemma w0 (ξ : V) (w : Form 0) (t : IncTuple 1) : wedge1 ξ w t = ξ (t.1 0) * w nilT := by
  rw [wval]; simp [dnil]
private lemma w1 (ξ : V) (w : Form 1) (t : IncTuple 2) : wedge1 ξ w t = ξ (t.1 0)*w (oneT (t.1 1)) - ξ (t.1 1)*w (oneT (t.1 0)) := by
  rw [wval,Fin.sum_univ_two]; simp [done, sub_eq_add_neg, Fin.succAbove]
private lemma square0 (ξ : V) (w : Form 0) : wedge1 ξ (wedge1 ξ w) = 0 := by
  ext t
  rw [w1, w0, w0]
  change ξ (t.1 0) * (ξ (t.1 1) * w nilT) - ξ (t.1 1) * (ξ (t.1 0) * w nilT) = 0
  ring
private lemma square1 (ξ : V) (w : Form 1) : wedge1 ξ (wedge1 ξ w) = 0 := by
  ext t
  rw [wval, Fin.sum_univ_three]
  simp [w1, del, Fin.succAbove] <;> ring

theorem symbol_complex (ξ : V) : (d1 ξ).comp (d0 ξ) = 0 ∧ (d2 ξ).comp (d1 ξ) = 0 ∧ (ξ ≠ 0 → LinearMap.ker (d0 ξ) = ⊥) := by
  refine ⟨?_, ?_, ?_⟩
  · apply LinearMap.ext
    intro w
    change Q2.orthogonalProjectionOnto (wedge1 ξ (wedge1 ξ w)) = 0
    rw [square0, map_zero]
  · apply LinearMap.ext
    intro w
    let u : Form 2 := wedge1 ξ w
    have hsq : wedge1 ξ u = 0 := square1 ξ w
    have hd : u - Q2.starProjection u ∈ f4Subspace := by
      simpa [Q2] using Q2.sub_starProjection_mem_orthogonal u
    have hw : wedge1 ξ (u - Q2.starProjection u) ∈ W3 :=
      Submodule.subset_span ⟨ξ, _, hd, rfl⟩
    change Q3.orthogonalProjectionOnto (wedge1 ξ (Q2.starProjection u)) = 0
    apply Q3.orthogonalProjectionOnto_eq_zero_iff.mpr
    simpa [Q3, map_sub, hsq] using W3.neg_mem hw
  · intro hn
    obtain ⟨i,hi⟩ : ∃ i : Fin 26, ξ i ≠ 0 := by
      by_contra! h
      exact hn (by ext i; exact h i)
    apply eq_bot_iff.mpr
    intro w hw
    have he := congrArg (fun z : Form 1 => z (oneT i)) (LinearMap.mem_ker.mp hw)
    change wedge1 ξ w (oneT i) = 0 at he
    rw [w0] at he
    have hz : w nilT = 0 := (mul_eq_zero.mp he).resolve_left hi
    change w = 0
    ext t
    have ht : t = nilT := Subtype.ext (funext fun i => i.elim0)
    simpa [ht] using hz
end F4InstantonComplex
