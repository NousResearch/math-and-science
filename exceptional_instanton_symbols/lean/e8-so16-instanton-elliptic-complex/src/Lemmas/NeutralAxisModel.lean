import Lemmas.RelLossAssembly
import Lemmas.CentralDeleted
import Lemmas.DelMedium268
namespace E8So16InstantonComplex.Neutral
open private canon fullCode from Lemmas.FullQuarticAssembly
noncomputable section
abbrev W : Weight 4 := ![2,2,2,2,2,2,1,1]
def live (m : Fin 128) (w : Weight 4) (t : IncTuple 4) := (∀ j, t.val j ≠ m) ∧ quarticKeep false w t
abbrev axisRank (m : Fin 128) (w : Weight 4) := Module.finrank ℂ ((splitIdeal 4).map (rowFilter (live m w)))
lemma shift (m : Fin 128) (w : Weight 4) : qRank true (xorWeight m w) = axisRank m w := by
  refine (quartic_rank_filtered _ _).trans ?_; apply monomial_filtered_rank (xorChange m) (xorPerm m) (fun _ => 1) (fun i => (xorChange_basis _ _).trans (one_smul _ _).symm) (xor_splitIdeal_two m)
  intro t; let σ := Tuple.sort ((xorPerm m) ∘ t.val)
  have hm (x : Fin 128) : xorIdx m x ≠ 0 ↔ x ≠ m := by
    have e : xorIdx m x = xorIdx m m ↔ x = m := (xorPerm m).injective.eq_iff
    simpa only [Central.xself] using not_congr e
  have en : (∀ j, (reord (xorPerm m) t).val j ≠ 0) ↔ ∀ j, t.val j ≠ m := by
    change (∀ j, xorIdx m (t.val (σ j)) ≠ 0) ↔ _
    simp only [hm]; exact (σ.surjective.forall (p:=fun j => t.val j ≠ m)).symm
  have hx := xor_keep m w t
  simp only [quarticKeep,notDeleted,true_or,true_and] at hx
  simp [live,quarticKeep,notDeleted,en,hx]
abbrev a : Fin 128 := 0
abbrev b := unmask 129
abbrev c := unmask 192
private lemma fullEq (w : Weight 4) (m : Fin 128) (σ : Equiv.Perm (Fin 8)) (h : w ∘ σ = xorWeight m W) : qRank false w = qRank false W ∧ qRank true w = axisRank m W := ⟨(quartic_perm_rank σ false w).symm.trans (h ▸ quartic_xor_rank m W),(quartic_perm_rank σ true w).symm.trans (h ▸ shift m W)⟩
lemma modelA : qRank false (deletedDecode8 4793481) = qRank false W ∧ qRank true (deletedDecode8 4793481) = axisRank a W := fullEq _ a Fin.revPerm (by decide +kernel)
lemma modelB : qRank false (deletedDecode8 6890641) = qRank false W ∧ qRank true (deletedDecode8 6890641) = axisRank b W := fullEq _ b (Equiv.swap 0 6) (by decide +kernel)
lemma modelC : qRank false (deletedDecode8 7152786) = qRank false W ∧ qRank true (deletedDecode8 7152786) = axisRank c W := fullEq _ c 1 (by decide +kernel)
lemma medium : qRank false (deletedDecode8 7152777) = 269 := by
  have z := (canon (deletedDecode8 7152777) (by decide +kernel) (by decide +kernel)).2
  exact z.trans ((congrArg (qRank false) (by decide +kernel : deletedDecode8 (fullCode (quarticPredict (deletedDecode8 7152777))) = (![2,2,2,2,1,1,1,1] : Weight 4))).trans QuarticSparse.full269)
theorem real_of_one_model (ha : qRank false W ≤ axisRank a W + 35) (hb : qRank false W ≤ axisRank b W + 7) (hc : qRank false W ≤ axisRank c W + 1) : RealDims ∧ RealBounds := by
  apply real_bounds_of_five_relative; intro p hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl
  · simpa only [modelA.1,modelA.2] using ha
  · simpa only [modelB.1,modelB.2] using hb
  · dsimp; rw [central_deleted, show deletedDecode8 4793490 = (fun _ => 2 : Weight 4) from by decide +kernel,central_full]
  · simpa only [modelC.1,modelC.2] using hc
  · dsimp; rw [medium,del_medium268]
end
end E8So16InstantonComplex.Neutral
