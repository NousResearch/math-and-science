import Lemmas.HighestRowDefects
namespace E6InstantonComplex.HB.Low
private def lin (w : List (Tr × ℤ)) : RowVec := (w.map (fun p => (p.2:ℂ) • zrow p.1)).sum
private lemma lin_apply (w : List (Tr × ℤ)) (c : GradeIdealIndex) : lin w c = (((w.map (fun p => p.2 * colZ c.1 c.2 p.1)).sum:ℤ):ℂ) := by
 induction w with
 | nil => simp [lin]
 | cons p w ih => simp only [lin,List.map_cons,List.sum_cons,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Int.cast_add,Int.cast_mul] at *; rw [ih]; rfl
theorem toSpan (j : Fin 7) (u : Tr) (w : List (Tr × ℤ)) (hk : ∀ p ∈ w, wt p.1 = (j.val:ℤ)-1 ∧ p.1.1 0 ≠ 0) (he : ∀ c : GradeIdealIndex, colZ c.1 c.2 u = (w.map (fun p => p.2 * colZ c.1 c.2 p.1)).sum) : zrow u ∈ Rspace j true := by
 have eq : zrow u = lin w := funext (fun c => ((congrArg (fun z : ℤ => (z:ℂ)) (he c)).trans (lin_apply w c).symm))
 rw [eq]; clear eq he; induction w with
 | nil => exact (Rspace j true).zero_mem
 | cons p w ih =>
   have hp := hk p (by simp)
   have hm : zrow p.1 ∈ Rspace j true := Submodule.subset_span ⟨⟨p.1,hp.1,fun _ => hp.2⟩,rfl⟩
   exact (Rspace j true).add_mem ((Rspace j true).smul_mem (p.2:ℂ) hm) (ih (fun q hq => hk q (by simp [hq])))
end E6InstantonComplex.HB.Low
