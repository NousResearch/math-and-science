import Lemmas.AxisRankMatrix
namespace Spin10InstantonComplex
noncomputable section
abbrev DelRow (k : ℕ) := Fin k ↪o Fin 31
def delLift {k} (t : DelRow k) : IncTuple k := ⟨fun i => (t i).succ,Fin.strictMono_succ.comp t.strictMono⟩
def delProj (k : ℕ) : CF k →ₗ[ℂ] (DelRow k → ℂ) := LinearMap.funLeft ℂ ℂ delLift
theorem delProj_surj (k : ℕ) : Function.Surjective (delProj k) := by
  apply Function.Injective.surjective_comp_right (f:=@delLift k)
  intro x y h; ext i; exact congrArg Fin.val (Fin.succ_inj.mp (congrArg (fun t : IncTuple k => t.val i) h))
def delLower {k} (u : IncTuple k) (h : ∀ i, u.val i ≠ 0) : DelRow k := OrderEmbedding.ofStrictMono (fun i => (u.val i).pred (h i)) (fun _ _ hij => Fin.pred_lt_pred_iff.mpr (u.property hij))
theorem delLift_lower {k} (u : IncTuple k) (h : ∀ i, u.val i ≠ 0) : delLift (delLower u h) = u := by
  apply Subtype.ext; funext i; exact Fin.succ_pred (u.val i) (h i)
def delPrepend {k} (u : IncTuple k) (h : ∀ i, u.val i ≠ 0) : IncTuple (k+1) := ⟨Fin.cons 0 u.val,by
  intro i j hij; cases i using Fin.cases with
  | zero => cases j using Fin.cases with
    | zero => exact (lt_irrefl _ hij).elim
    | succ j => simp only [Fin.cons_zero,Fin.cons_succ]; exact Fin.pos_iff_ne_zero.mpr (h j)
  | succ i => cases j using Fin.cases with
    | zero => exact (Fin.not_lt_zero _ hij).elim
    | succ j => exact u.property (Fin.succ_lt_succ_iff.mp hij)⟩
def delTail {k} (t : IncTuple (k+1)) : IncTuple k := ⟨t.val ∘ Fin.succ,t.property.comp Fin.strictMono_succ⟩
theorem delTail_pos {k} (t : IncTuple (k+1)) (j : Fin k) : (delTail t).val j ≠ 0 := by
  have h := t.property (Fin.succ_pos j); change t.val j.succ ≠ 0; exact ne_of_gt ((Fin.zero_le _).trans_lt h)
theorem delWedge_apply {k} (w : CF k) (t : IncTuple (k+1)) : cwedge k (axis 0) w t = if t.val 0 = 0 then w (delTail t) else 0 := by
  change (∑ j : Fin (k+1), _) = _
  rw [Fin.sum_univ_succ]
  have he (j : Fin k) : axis 0 (t.val j.succ) = 0 := by simp [axis,show t.val j.succ ≠ 0 from delTail_pos t j]
  simp only [he,mul_zero,zero_mul,Finset.sum_const_zero,add_zero,Fin.val_zero,pow_zero,one_mul]
  have hd : (⟨t.val ∘ (0 : Fin (k+1)).succAbove,t.property.comp (Fin.strictMono_succAbove _)⟩ : IncTuple k) = delTail t := by apply Subtype.ext; funext i; simp [delTail]
  rw [hd]; simp [axis,Pi.single_apply,ite_mul]

theorem delProj_ker (k : ℕ) : (delProj (k+1)).ker = (cwedge k (axis 0)).range := by
  classical
  ext w; constructor
  · intro hw
    have H (s : DelRow (k+1)) : w (delLift s) = 0 := congrFun (LinearMap.mem_ker.mp hw) s
    let v : CF k := fun u => if h : ∀ i, u.val i ≠ 0 then w (delPrepend u h) else 0
    refine ⟨v,?_⟩; funext t; rw [delWedge_apply]
    by_cases h : t.val 0 = 0
    · simp only [h,ite_true,v,dite_eq_left (delTail_pos t)]
      congr 1; apply Subtype.ext; funext j; cases j using Fin.cases with
      | zero => exact h.symm
      | succ j => rfl
    · have h' (i) : t.val i ≠ 0 := by have hi := t.property.monotone (Fin.zero_le i); intro e; rw [e] at hi; exact h (le_antisymm hi (Fin.zero_le _))
      simpa only [h,ite_false,delLift_lower] using (H (delLower t h')).symm
  · rintro ⟨v,rfl⟩; apply LinearMap.mem_ker.mpr; funext s
    change cwedge k (axis 0) v (delLift s) = 0
    rw [delWedge_apply,if_neg]; exact Fin.succ_ne_zero _

def delIdeal (k : ℕ) := (splitIdeal k).map (delProj k)
theorem delQuot_rank (k : ℕ) : Module.finrank ℂ (CF (k+1) ⧸ splitAug k (axis 0)) = Module.finrank ℂ ((DelRow (k+1) → ℂ) ⧸ delIdeal (k+1)) := by
  let F := (delIdeal (k+1)).mkQ.comp (delProj (k+1))
  have he : F.ker = splitAug k (axis 0) := by
    change ((delIdeal (k+1)).mkQ.comp _).ker = _
    rw [LinearMap.ker_comp,Submodule.ker_mkQ,delIdeal,Submodule.comap_map_eq,delProj_ker]; rfl
  rw [← he]; exact (F.quotKerEquivOfSurjective ((delIdeal (k+1)).mkQ_surjective.comp (delProj_surj (k+1)))).finrank_eq
end
end Spin10InstantonComplex
