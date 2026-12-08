import Lemmas.RelQuarticData
import Lemmas.PullRank
import Lemmas.BilCF
namespace F4Sp3Sp1InstantonComplex.RelQ
noncomputable section
private theorem nz (s : S) (i : U) : (sign s i : ℂ) ≠ 0 := by dsimp [sign]; split_ifs <;> norm_num
private def E (s : S) : CV ≃ₗ[ℂ] CV :=
  let e := Equiv.ofBijective (P s) (pinj s).bijective_of_finite
  (LinearEquiv.piCongrRight (fun i => LinearEquiv.smulOfUnit (M:=ℂ) (Units.mk0 (sign s i : ℂ) (nz s i)))) ≪≫ₗ LinearEquiv.funCongrLeft ℂ ℂ e.symm
private theorem E_col (s : S) (i : U) : E s (cb i) = (sign s i : ℂ) • cb (P s i) := by
  let e := Equiv.ofBijective (P s) (pinj s).bijective_of_finite
  funext j
  change (sign s (e.symm j) : ℂ) * cb i (e.symm j) = (sign s i : ℂ) * cb (e i) j
  by_cases h : j=e i
  · subst j; simp [cb,Pi.basisFun_apply]
  · have hh : e.symm j ≠ i := fun h' => h (e.symm_apply_eq.mp h')
    simp [cb,Pi.basisFun_apply,Pi.single_eq_of_ne h,Pi.single_eq_of_ne hh]
private theorem E_dual (s : S) (i : U) : cpull1 (E s) (Pi.single (P s i) (1:ℂ)) = (sign s i : ℂ) • (Pi.single i (1:ℂ) : CV) := by
  funext j
  change cb.constr ℂ (Pi.single (P s i) (1:ℂ)) (E s (cb j)) = (sign s i : ℂ) * (Pi.single i (1:ℂ) : CV) j
  rw [E_col,map_smul,Module.Basis.constr_basis]
  by_cases h : j=i
  · subst j; simp
  · have hh : P s j ≠ P s i := fun e => h (pinj s e)
    simp [Pi.single_eq_of_ne h,Pi.single_eq_of_ne hh]
private theorem rank_smul {k : ℕ} (T : Submodule ℂ (CF (k+1))) (u : CV) (a : ℂ) (ha : a≠0) : cRank T (a • u) = cRank T u := by
  have he : T.mkQ.comp (cwedge (a • u)) = a • T.mkQ.comp (cwedge u) := by
    apply LinearMap.ext; intro v
    change T.mkQ (cwedge (a • u) v) = a • T.mkQ (cwedge u v)
    rw [← map_smul]
    congr 1; funext t; simp [cwedge,Finset.mul_sum,mul_left_comm,mul_assoc]
  unfold cRank; rw [he,LinearMap.range_smul _ a ha]
private def pairT (i j : U) (h : i < j) : IncTuple 2 := ⟨![i,j],Fin.strictMono_iff_lt_succ.mpr (by intro k; fin_cases k; exact h)⟩
private lemma bil_lt (g : G) (i j : U) (h : i < j) : bilCF (splitForm g) (cb i) (cb j) = (ZRows.val (C3Sparse.pairs g) (i,j) : ℂ) := by
  have H := cfAlt_apply (splitForm g) (pairT i j h)
  have he : cb ∘ (pairT i j h).val = ![cb i,cb j] := by funext k; fin_cases k <;> rfl
  rw [he] at H
  change cfAlt 2 _ ![cb i,cb j] = _
  rw [H]; change (splitEntry g i j : ℂ) = _; rw [fastSplitEntry_spec,C3Sparse.pair_spec _ _ _ h]
private lemma bil_skew (g : G) (i j : U) : bilCF (splitForm g) (cb i) (cb j) = (skew g i j : ℂ) := by
  rcases lt_trichotomy i j with h|rfl|h
  · simpa [skew,h] using bil_lt g i j h
  · have H := (cfAlt 2 (splitForm g)).map_eq_zero_of_eq ![cb i,cb i] (i:=0) (j:=1) rfl (by decide)
    change bilCF _ _ _ = 0 at H; simpa [skew] using H
  · have hh : cfAlt 2 (splitForm g) ![cb i,cb j] = -cfAlt 2 (splitForm g) ![cb j,cb i] := by
      convert (cfAlt 2 (splitForm g)).map_swap ![cb j,cb i] (i:=0) (j:=1) (by decide) using 1
      congr 1; funext k; fin_cases k <;> simp
    change bilCF _ _ _ = -bilCF _ _ _ at hh
    rw [hh,bil_lt _ _ _ h]; simp [skew,not_lt_of_gt h,h]
def EntryCertificate := ∀ (s:S) (g:G) (i j:U), i < j → sign s i * sign s j * skew g (P s i) (P s j) = signG s g * skew (permG s g) i j
private lemma gen (hc : EntryCertificate) (s : S) (g : G) : cpull (E s) 2 (splitForm g) = (signG s g : ℂ) • splitForm (permG s g) := by
  funext t; let i := t.val 0; let j := t.val 1
  have h : i < j := t.property (by decide : (0: Fin 2)<1)
  rw [cpull_apply]
  have he : (fun r => E s (cb (t.val r))) = ![E s (cb i),E s (cb j)] := by funext r; fin_cases r <;> rfl
  rw [he]; change bilCF _ _ _ = (signG s g : ℂ) * (splitEntry (permG s g) i j : ℂ)
  rw [E_col,E_col]; simp only [map_smul,LinearMap.smul_apply,smul_eq_mul,bil_skew]
  rw [fastSplitEntry_spec,←C3Sparse.pair_spec _ _ _ h]
  have H := congrArg (Int.cast : ℤ → ℂ) (hc s g i j h)
  rw [show skew (permG s g) i j = _ from ite_eq_left h] at H
  push_cast at H; linear_combination H
private lemma two_inv (hc : EntryCertificate) (s : S) : C2a.map (cpull (E s) 2).toLinearMap = C2a := by
  apply Submodule.eq_of_le_of_finrank_le
  · rw [C2a,Submodule.map_span]; apply Submodule.span_le.mpr; rintro _ ⟨_,⟨g,rfl⟩,rfl⟩
    change cpull (E s) 2 (splitForm g) ∈ C2a
    rw [gen hc]; exact C2a.smul_mem _ (Submodule.subset_span ⟨_,rfl⟩)
  · exact (Submodule.equivMapOfInjective _ (cpull (E s) 2).injective C2a).finrank_eq.le
private theorem step (hc : EntryCertificate) (s : S) (i : U) : cRank C4a (Pi.single (P s i) 1) = cRank C4a (Pi.single i 1) := by
  have h4 : C4a.map (cpull (E s) 4).toLinearMap = C4a := by rw [C4a,C3a,cpull_succ,cpull_succ,two_inv hc]
  have H := cpull_rank (E s) C4a (Pi.single (P s i) 1)
  rw [h4,E_dual,rank_smul _ _ _ (nz s i)] at H; exact H
theorem orbit_reduce (hc : EntryCertificate) (i : U) : cRank C4a (Pi.single i 1) = cRank C4a (Pi.single (rep i) 1) := by
  have loop (l : List S) (j : U) : cRank C4a (Pi.single (l.foldl (fun j s => P s j) j) 1) = cRank C4a (Pi.single j 1) := by
    induction l generalizing j with
    | nil => rfl
    | cons s l ih => exact (ih (P s j)).trans (step hc s j)
  simpa only [path_ok] using loop (path i) (rep i)
end
end F4Sp3Sp1InstantonComplex.RelQ
