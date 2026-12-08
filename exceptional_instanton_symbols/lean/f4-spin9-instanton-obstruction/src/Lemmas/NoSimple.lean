import Lemmas.SpinModel
import Lemmas.NsPencil
namespace F4Spin9InstantonObstruction
noncomputable section
open NsBlocks
private def singletonN (i : Fin 16) : IncTuple 1 := ⟨fun _ => i, fun a b h => by omega⟩
private def pl (x y : Fin 16 → ℝ) (r c : Fin 16) := x r * y c - x c * y r
private lemma wval (x : V) (y : Form 1) (t : IncTuple 2) : wedge1 x y t = pl x (fun i => y (singletonN i)) (t.1 0) (t.1 1) := by
  have h0 : (⟨t.1 ∘ (0 : Fin 2).succAbove, t.2.comp (Fin.strictMono_succAbove 0)⟩ : IncTuple 1) = singletonN (t.1 1) := by ext j; fin_cases j; rfl
  have h1 : (⟨t.1 ∘ (1 : Fin 2).succAbove, t.2.comp (Fin.strictMono_succAbove 1)⟩ : IncTuple 1) = singletonN (t.1 0) := by ext j; fin_cases j; rfl
  change (∑ j : Fin 2, (-1 : ℝ) ^ j.val * x (t.1 j) * y ⟨t.1 ∘ j.succAbove, t.2.comp (Fin.strictMono_succAbove j)⟩) = _
  rw [Fin.sum_univ_two]; dsimp only; rw [h0,h1]; simp [pl, sub_eq_add_neg]
private def pairN (r c : Fin 16) (h : r < c) : IncTuple 2 := ⟨![r,c], Fin.strictMono_iff_lt_succ.mpr (by intro i; fin_cases i; exact h)⟩
private theorem total_skew (w : Fin 36 → ℝ) (r c : Fin 16) : total w r c = -total w c r := by
  unfold total; rw [← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intro g _
  rw [← entry_spec, ← entry_spec, CliffEntry.skew g r c, mul_neg]
private lemma coords (x : V) (y : Form 1) (h : wedge1 x y ∈ spin9Subspace) : ∃ w : Fin 36 → ℝ, ∀ r c, total w r c = pl x (fun i => y (singletonN i)) r c := by
  obtain ⟨w, hw⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp h
  have H (r c : Fin 16) (hlt : r < c) : total w r c = pl x (fun i => y (singletonN i)) r c := by
    have he := congrArg (fun z : Form 2 => z (pairN r c hlt)) hw
    rw [wval] at he
    simpa [spin9Form, pairN, total, entry_spec] using he
  refine ⟨w, fun r c => ?_⟩
  rcases lt_trichotomy r c with hl|rfl|hg
  · exact H _ _ hl
  · have hh := total_skew w r r; simp [pl]; linarith
  · rw [total_skew, H c r hg]; unfold pl; ring
private theorem either_zero (x y : Fin 16 → ℝ) (hm : ∀ r c, pl x y (lo r) (hi c) = 0) : (∀ r c, pl x y (lo r) (lo c) = 0) ∨ ∀ r c, pl x y (hi r) (hi c) = 0 := by
  by_cases h : ∀ r c, pl x y (lo r) (lo c) = 0
  · exact Or.inl h
  push Not at h; obtain ⟨i,j,hij⟩ := h
  right; intro r c; apply (mul_eq_zero.mp ?_).resolve_left hij
  have hp : pl x y (lo i) (lo j) * pl x y (hi r) (hi c) = pl x y (lo i) (hi r) * pl x y (lo j) (hi c) - pl x y (lo i) (hi c) * pl x y (lo j) (hi r) := by unfold pl; ring
  simp [hp,hm]
private theorem partition (i : Fin 16) : (∃ r, lo r = i) ∨ ∃ r, hi r = i := by
  by_cases h : i.val < 8
  · left; exact ⟨⟨i.val,h⟩, rfl⟩
  · right; refine ⟨⟨i.val - 8, by omega⟩, ?_⟩; apply Fin.ext; change 8 + (i.val - 8) = i.val; omega

theorem noSimple : ∀ (ξ : V) (η : Form 1), wedge1 ξ η ∈ spin9Subspace → wedge1 ξ η = 0 := by
  intro x η h
  let y := fun i => η (singletonN i)
  obtain ⟨w,D⟩ := coords x η h
  change ∀ r c, total w r c = pl x y r c at D
  have hm := mixed_zero w x y (fun r c => D (lo r) (hi c))
  have he := either_zero x y (fun r c => (D _ _).symm.trans (hm r c))
  have H : (∀ r c, total w (lo r) (lo c) = 0) ∧ (∀ r c, total w (hi r) (hi c) = 0) := by
    rcases he with hl | hh
    · have H : ∀ r c, total w (lo r) (lo c) = 0 := fun r c => (D _ _).trans (hl r c)
      exact ⟨H,transfer w false H⟩
    · have H : ∀ r c, total w (hi r) (hi c) = 0 := fun r c => (D _ _).trans (hh r c)
      exact ⟨transfer w true H,H⟩
  have hz (r c : Fin 16) : total w r c = 0 := by
    rcases partition r with ⟨i,rfl⟩ | ⟨i,rfl⟩ <;> rcases partition c with ⟨j,rfl⟩ | ⟨j,rfl⟩
    · exact H.1 i j
    · exact hm i j
    · rw [total_skew, hm, neg_zero]
    · exact H.2 i j
  ext t; rw [wval]; exact (D _ _).symm.trans (hz _ _)
end
end F4Spin9InstantonObstruction
