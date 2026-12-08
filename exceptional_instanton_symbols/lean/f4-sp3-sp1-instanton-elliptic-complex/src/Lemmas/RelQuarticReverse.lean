import Lemmas.RelQuarticAssembly
namespace F4Sp3Sp1InstantonComplex.RelQ
open C3Sparse ZRows
open private diag tri tp from Lemmas.RelQuarticAssembly
open private val_enrich raw_small from Lemmas.RelQuarticCover
noncomputable section
abbrev pivVec (j : ℕ) (t : IncTuple 4) : ℂ := val (bRow j) (order (tk t))
def sumV (l : List (ℕ × ℤ)) : CF 4 := (l.map (fun p => (p.2:ℂ) • pivVec p.1)).sum
private lemma sum_spec (l : List (ℕ × ℤ)) (t : IncTuple 4) : sumV l t = (((l.map (fun p => p.2 * val (bRow p.1) (order (tk t)))).sum : ℤ):ℂ) := by
  induction l with
  | nil => simp [sumV]
  | cons p l ih => change ((p.2:ℂ) * pivVec p.1 t + sumV l t) = _; simp [ih,pivVec]
private theorem raw_mem (i : ℕ) : FourSyz.fw i ∈ C4a := by
  rw [z_rows_spec.2]
  have he : FourSyz.fw i = (fun t => (zFour ((FourSyz.pp (i/24)).1,(FourSyz.pp (i/24)).2,Fin.ofNat 24 i) t : ℂ)) := by
    funext t; unfold FourSyz.fw FourSyz.vw; rw [FourSyz.rows_spec]
  rw [he]; exact Submodule.subset_span ⟨_,rfl⟩
private theorem source_mem (i : ℕ) (ok : rowTest i) : sumV (fRow i) ∈ C4a := by
  have hz := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).2
  have eqn : sumV (fRow i) = (fac i : ℂ) • FourSyz.fw i := by
    funext t; rw [sum_spec]
    change _ = (fac i : ℂ) * ((val (FourSyz.vw i) (tk t) : ℤ) : ℂ)
    rw [← Int.cast_mul]; congr 1
    have H := C3Sparse.valZero _ hz (order (tk t))
    rw [eval_normalize,valAppend,val_scale',val_scale',val_combine',val_enrich _ (raw_small i) _ (by unfold tk FourSyz.key4; omega)] at H
    exact (eq_of_sub_eq_zero (by simpa only [sub_eq_add_neg,neg_one_mul] using H)).symm
  rw [eqn]; exact C4a.smul_mem _ (raw_mem i)
private lemma sum_mem_of (l : List (ℕ × ℤ)) (h : ∀ p ∈ l, pivVec p.1 ∈ C4a) : sumV l ∈ C4a := by
  induction l with
  | nil => exact C4a.zero_mem
  | cons p l ih => exact C4a.add_mem (C4a.smul_mem _ (h p (by simp))) (ih (fun q hq => h q (by simp [hq])))
theorem reverse_of_witnesses (h : ∀ n : Fin 9072, rowTest n) (w : ∀ j : J, ∃ (i : Fin 9072) (l : ZL) (c : ℤ), fRow i = l ++ [(j.val,c)] ∧ c ≠ 0 ∧ ∀ p ∈ l,p.1 < j.val) : ZRows.spanC vk ≤ C4a := by
  have allmem (j:J) : pivVec j.val ∈ C4a := by
    induction j using WellFoundedLT.induction with
    | ind j ih =>
      obtain ⟨i,l,c,e,hn,hl⟩ := w j
      have m := source_mem i (h i); rw [e] at m
      have prev := sum_mem_of l (fun p hp => ih ⟨p.1,(hl p hp).trans j.isLt⟩ (hl p hp))
      have eqn : sumV (l ++ [(j.val,c)]) = sumV l + (c:ℂ) • pivVec j.val := by simp [sumV]
      rw [eqn] at m
      exact (C4a.smul_mem_iff (show (c:ℂ) ≠ 0 by exact_mod_cast hn)).mp (by simpa using C4a.sub_mem m prev)
  apply Submodule.span_le.mpr; rintro _ ⟨j,rfl⟩; exact allmem j
end
end F4Sp3Sp1InstantonComplex.RelQ
