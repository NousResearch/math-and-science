import Lemmas.AxisLin
import Lemmas.AxisRankTransport
import Lemmas.AxisCertificate
namespace E8E7Sp1InstantonComplex
noncomputable section
private def axTup (i j : Fin 112) (h : i < j) : IncTuple 2 := ⟨![i,j],Fin.strictMono_iff_lt_succ.mpr (by intro k; fin_cases k; exact h)⟩
private lemma axAltLt (g : Fin 136) {i j : Fin 112} (h : i < j) : AxisCfAlt 2 (splitForm g) ![AxisCb i,AxisCb j] = (axEntry g i j : ℂ) := by
  have H := AxisCfApply (splitForm g) (axTup i j h)
  have he : AxisCb ∘ (axTup i j h).val = ![AxisCb i,AxisCb j] := by funext k; fin_cases k <;> rfl
  rw [he] at H; rw [axEntry,ite_eq_left h]; exact H
private theorem axEval (g : Fin 136) (i j : Fin 112) : AxisCfAlt 2 (splitForm g) ![AxisCb i,AxisCb j] = (axEntry g i j : ℂ) := by
  rcases lt_trichotomy i j with h|rfl|h
  · exact axAltLt g h
  · rw [(AxisCfAlt 2 (splitForm g)).map_eq_zero_of_eq ![AxisCb i,AxisCb i] (i:=0) (j:=1) rfl (by decide)]; simp [axEntry]
  · have he := (AxisCfAlt 2 (splitForm g)).map_swap ![AxisCb j,AxisCb i] (i:=0) (j:=1) (by decide)
    have he' : ((![AxisCb j,AxisCb i]) ∘ Equiv.swap 0 1) = ![AxisCb i,AxisCb j] := by funext k; fin_cases k <;> simp
    rw [he'] at he; rw [he,axAltLt g h]; simp [axEntry,h,not_lt.mpr h.le]
theorem axis_symmetry_of_checks (H : ∀ q g i j, AxTest q g i j) (k : ℕ) (m : Fin 112) : splitRank k (axis m) = splitRank k (axis 0) := by
  apply axis_orbit (fun j => splitRank k (axis j) = splitRank k (axis 0)) rfl _ m
  intro q i hi
  have hn : (axSign q i:ℂ) ≠ 0 := by unfold axSign; split <;> norm_num
  have h2 : (splitIdeal false 2).map (AxisPull (axLin q) 2).toLinearMap ≤ splitIdeal false 2 := by
    rw [splitIdeal,Submodule.map_span,Submodule.span_le]
    rintro _ ⟨_,⟨g,_,rfl⟩,rfl⟩
    have hf : AxisPull (axLin q) 2 (splitForm g) = ((axCert q g).1:ℂ) • splitForm (axCert q g).2 + (axExtra q g:ℂ) • splitForm 6 := by
      funext t
      rw [AxisPullApply]; simp_rw [axLinCb]; rw [AlternatingMap.map_smul_univ,Fin.prod_univ_two]
      have hv : (fun a => AxisCb (axMove q (t.val a))) = ![AxisCb (axMove q (t.val 0)),AxisCb (axMove q (t.val 1))] := by funext a; fin_cases a <;> rfl
      rw [hv,axEval]
      have hlt : t.val 0 < t.val 1 := t.property (by decide)
      have he (f : Fin 136) : splitForm f t = (axEntry f (t.val 0) (t.val 1) : ℂ) := by rw [axEntry,ite_eq_left hlt]; rfl
      simp only [Pi.add_apply,Pi.smul_apply,he,smul_eq_mul]
      exact_mod_cast H q g (t.val 0) (t.val 1)
    change AxisPull (axLin q) 2 (splitForm g) ∈ _
    rw [hf]; apply Submodule.add_mem <;> apply Submodule.smul_mem <;> apply Submodule.subset_span <;> exact ⟨_,Or.inl rfl,rfl⟩
  have hs := axis_rank_transport (axLin q) h2 k (axis (axMove q i))
  rw [axPullLine,axis_rank_smul _ hn] at hs
  exact hs.symm.trans hi
end
end E8E7Sp1InstantonComplex
