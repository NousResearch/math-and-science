import Lemmas.HighestWallAxes
import Lemmas.HighestWedgeProjection
namespace E6InstantonComplex
noncomputable section
abbrev GradePair (j : Fin 7) := {t : IncTuple 2 // highestWeight (t.val 0) + highestWeight (t.val 1) = (j.val:ℤ)-3}
def gradeRawPair (t : IncTuple 2) : PencilC (Form 2) := pencilWedge 1 (highestMixedAxis (t.val 0)) ((highestOneForm.baseChange ℂ) (highestMixedAxis (t.val 1)))
def gradeTriple (a : Fin 54) (t : IncTuple 2) : PencilC Q3 := highestProjectThree (pencilWedge 2 (highestMixedAxis a) (gradeRawPair t))
def gradeOff (k : Fin 7) : Submodule ℂ (PencilC Q3) := Submodule.span ℂ {y | ∃ (a : Fin 54) (t : IncTuple 2), highestWeight a + (highestWeight (t.val 0) + highestWeight (t.val 1)) ≠ (k.val:ℤ)-1 ∧ y = gradeTriple a t}
def gradeInputs (j : Fin 7) : (GradePair j → ℂ) →ₗ[ℂ] PencilC Q2 := by classical exact Fintype.linearCombination ℂ (fun t : GradePair j => highestProjectTwo (gradeRawPair t.val))
def gradeEntry (k j : Fin 7) (z : PencilC V) := (gradeOff k).mkQ.comp ((pencilD z).comp (gradeInputs j))
def highestBlock (j : Fin 7) := gradeEntry j j pencilAlpha
private lemma kill (k j : Fin 7) (a : Fin 54) (h : highestWeight a + ((j.val:ℤ)-3) ≠ (k.val:ℤ)-1) (v : GradePair j → ℂ) : gradeEntry k j (highestMixedAxis a) v = 0 := by
  classical
  change (gradeOff k).mkQ (pencilD _ (Fintype.linearCombination ℂ _ v)) = 0
  rw [Fintype.linearCombination_apply,map_sum,map_sum]
  apply Finset.sum_eq_zero; intro t _
  simp only [map_smul,highestWedgeProjection]; change v t • (gradeOff k).mkQ (gradeTriple a t.val) = 0
  have tt := t.property
  have hh : highestWeight a + (highestWeight (t.val.val 0) + highestWeight (t.val.val 1)) ≠ (↑k:ℤ)-1 := fun e => h ((congrArg (highestWeight a + ·) tt).symm.trans e)
  have ht : gradeTriple a t.val ∈ gradeOff k := Submodule.subset_span (show gradeTriple a t.val ∈ {y | ∃ (a : Fin 54) (t : IncTuple 2), highestWeight a + (highestWeight (t.val 0) + highestWeight (t.val 1)) ≠ (k.val:ℤ)-1 ∧ y = gradeTriple a t} from ⟨a,t.val,hh,rfl⟩)
  rw [Submodule.mkQ_apply,(Submodule.Quotient.mk_eq_zero _).mpr ht,smul_zero]
private lemma offdiag (k j : Fin 7) (h : j ≠ k) (v : GradePair j → ℂ) : gradeEntry k j pencilAlpha v = 0 := by
  have ha := kill k j 0 (by rw [(highestWeight_top 0).mpr rfl]; have := Fin.val_ne_of_ne h; omega) v
  change (gradeOff k).mkQ (pencilD pencilAlpha (gradeInputs j v)) = 0
  rw [highestMixedZero]; simp only [map_smul,LinearMap.smul_apply]; change _ • (gradeEntry k j (highestMixedAxis 0) v) = 0; rw [ha,smul_zero]
private lemma wallkill (k j : Fin 7) (h : j ≤ k) (z : PencilC V) (hz : z ∈ pencilTop.ker) (v : GradePair j → ℂ) : gradeEntry k j z v = 0 := by
  rw [← highestWallAxes] at hz
  induction hz using Submodule.span_induction with
  | mem x hx => rcases hx with ⟨a,rfl⟩; apply kill; have := highestWeight_wall a; have h' : j.val ≤ k.val := h; omega
  | zero => simp [gradeEntry]
  | add x y _ _ hx hy => simpa [gradeEntry,map_add,hx,hy] using congrArg₂ (·+·) hx hy
  | smul a x _ hx => simpa [gradeEntry,map_smul] using congrArg (a • ·) hx
private theorem blockSplits {E F : Type*} [AddCommGroup E] [AddCommGroup F] [Module ℂ E] [Module ℂ F] (f : E →ₗ[ℂ] F) : ∃ (s : f.range →ₗ[ℂ] E) (p : F →ₗ[ℂ] f.range), (∀ u, f (s u) = (u : F)) ∧ ∀ u : f.range, p (u : F) = u := by
  obtain ⟨s,hs⟩ := f.rangeRestrict.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr f.surjective_rangeRestrict)
  obtain ⟨p,hp⟩ := f.range.subtype.exists_leftInverse_of_injective f.range.ker_subtype
  exact ⟨s,p,fun u => congrArg Subtype.val (LinearMap.congr_fun hs u), LinearMap.congr_fun hp⟩
private def blockFlag {T : Fin 7 → Type*} [∀ j, AddCommGroup (T j)] [∀ j, Module ℂ (T j)] (n : ℕ) : Submodule ℂ (∀ j, T j) where
  carrier := {u | ∀ k : Fin 7, n ≤ k.val → u k = 0}
  zero_mem' := by simp
  add_mem' := by intro x y hx hy j hj; simp [hx j hj,hy j hj]
  smul_mem' := by intro a x h j hj; simp [h j hj]
/-- Construct the seven block sections and retractions, requiring only their numerical total rank. -/
theorem highestBlockSections (r : ∑ j : Fin 7, Module.finrank ℂ (highestBlock j).range = 1299) : Nonempty GradedPencilBase := by
  classical
  choose s p hs hp using fun j : Fin 7 => blockSplits (highestBlock j)
  let U := (j : Fin 7) → (highestBlock j).range
  letI : ∀ j, Module.Free ℂ (highestBlock j).range := fun j => Module.Free.of_divisionRing _ _
  letI : ∀ j, FiniteDimensional ℂ (highestBlock j).range := fun j => inferInstance
  letI : Module.Free ℂ U := Module.Free.pi ℂ (fun j => (highestBlock j).range)
  let E : UChart ≃ₗ[ℂ] U := LinearEquiv.ofFinrankEq _ _ (by dsimp only [U]; rw [Module.finrank_pi_fintype ℂ (M:=fun j => (highestBlock j).range)]; simpa [UChart,coordV] using r.symm)
  let I : U →ₗ[ℂ] PencilC Q2 := ∑ j : Fin 7, ((gradeInputs j).comp (s j)).comp (LinearMap.proj j)
  let H : PencilC Q3 →ₗ[ℂ] U := LinearMap.pi fun j => (p j).comp (gradeOff j).mkQ
  have act (z : PencilC V) (u : U) (k : Fin 7) : H (pencilD z (I u)) k = ∑ j, p k (gradeEntry k j z (s j (u j))) := by
    change p k ((gradeOff k).mkQ (pencilD z (I u))) = _
    simp only [I,LinearMap.sum_apply,LinearMap.comp_apply,map_sum,gradeEntry]; rfl
  have inv (u : U) : H (pencilD pencilAlpha (I u)) = u := by
    funext k; rw [act,Finset.sum_eq_single k]
    · change p k (highestBlock k (s k (u k))) = u k; rw [hs k,hp k]
    · intro j _ hj; rw [offdiag k j hj,map_zero]
    · simp
  let flag (n : ℕ) := (blockFlag (T:=fun j => (highestBlock j).range) n).comap E.toLinearMap
  refine ⟨⟨I.comp E.toLinearMap,E.symm.toLinearMap.comp H,?_,flag,?_,?_,?_⟩⟩
  · apply LinearMap.ext; intro u; change E.symm (H (pencilD pencilAlpha (I (E u)))) = u; rw [inv,E.symm_apply_apply]
  · apply le_antisymm _ bot_le; intro u hu; change u = 0; apply E.injective; rw [map_zero]; funext k; exact hu k (Nat.zero_le _)
  · apply Submodule.eq_top_iff'.mpr; intro u k hk; exact False.elim (by omega)
  · intro z hz n _ u hu; change ∀ k : Fin 7, n ≤ k.val → (E (E.symm (H (pencilD z (I (E u)))))) k = 0
    rw [E.apply_symm_apply]; intro k hk; rw [act]; apply Finset.sum_eq_zero; intro j _
    by_cases hj : n+1 ≤ j.val
    · have hzero : (E u) j = 0 := hu j hj; rw [hzero,map_zero,map_zero,map_zero]
    · rw [wallkill k j (show j ≤ k from Nat.le_of_lt_succ (by omega)) z hz,map_zero]
end
end E6InstantonComplex
