import Lemmas.QuarticOrbits
namespace E7Spin12Sp1InstantonComplex
private def tgt (g : Fin 69) (j : Fin 64) : ℕ × ℕ :=
  let m := 63 ^^^ smask j; let t := j.val%2; let a := g.val-6; let pr := pairs15.getD (a/4) (0,1)
  if g.val < 6 ∨ g.val = 66 then (m,1-t) else if g.val < 66 then (m ^^^ (1 <<< pr.1) ^^^ (1 <<< pr.2),1-t) else (m,t)
private def active (g : Fin 69) (j : Fin 64) : Prop :=
  let m := 63 ^^^ smask j; let t := j.val%2; let a := g.val-6; let pr := pairs15.getD (a/4) (0,1)
  if g.val < 6 ∨ g.val = 66 then True else if g.val < 66 then sbit m pr.1 = a%4/2 ∧ sbit m pr.2 = a%2 else 1-t = g.val-67
private instance (g j) : Decidable (active g j) := by unfold active; dsimp only; infer_instance
private def rawWt (p : ℕ × ℕ) (u : Fin 7) := if u.val=6 then paritySign p.2 else paritySign (sbit p.1 u.val)
private theorem support (g : Fin 69) (i j : Fin 64) (h : splitEntry g i j ≠ 0) : (smask i,i.val%2) = tgt g j ∧ active g j := by
  unfold splitEntry at h; dsimp only at h; have hn := right_ne_zero_of_mul h
  by_cases h1 : g.val < 6
  · simp [tgt,active,h1]; simp only [ite_eq_left_iff,ite_eq_left h1] at hn
    split at hn <;> simp_all
  · by_cases h2 : g.val < 66
    · have h3 : g.val ≠ 66 := by omega
      simp [tgt,active,h1,h2,h3]; simp only [ite_eq_right h1,ite_eq_left h2] at hn
      split at hn <;> simp_all
    · by_cases h3 : g.val=66
      · simp [tgt,active,h1,h2,h3]; simp only [ite_eq_right h1,ite_eq_right h2,ite_eq_left h3] at hn
        split at hn <;> simp_all
      · simp [tgt,active,h1,h2,h3]; simp only [ite_eq_right h1,ite_eq_right h2,ite_eq_right h3] at hn
        split at hn <;> simp_all
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
private theorem small : ∀ (g : Fin 69) (j : Fin 64), active g j → ∀ u, rawWt (tgt g j) u + vecWt j u = genWt g u := by decide +kernel
theorem quartic_split_entry_weight (g : Fin 69) (i j : Fin 64) (h : splitEntry g i j ≠ 0) : vecWt i + vecWt j = genWt g := by
  obtain ⟨he,ha⟩ := support g i j h; funext u
  change rawWt (smask i,i.val%2) u + vecWt j u = _
  rw [he]; exact small g j ha u
def quartic_row_wt {k} (t : IncTuple k) : Weight := fun a => ∑ j, vecWt (t.val j) a
private theorem raise {k} (i : Fin 64) (v : CF k) (w : Weight) (h : ∀ t, v t ≠ 0 → quartic_row_wt t = w) (t : IncTuple (k+1)) (hn : cwedge (Pi.single i 1) v t ≠ 0) : quartic_row_wt t = vecWt i + w := by
  simp only [cwedge,LinearMap.coe_mk,AddHom.coe_mk] at hn
  obtain ⟨j,_,hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  have hi : t.val j = i := by by_contra he; exact hj (by simp [Pi.single_apply,he])
  have hv := h _ (right_ne_zero_of_mul hj)
  funext a; change (∑ l, vecWt (t.val l) a) = _
  rw [Fin.sum_univ_succAbove (fun l => vecWt (t.val l) a) j,hi,←hv]; rfl
theorem quartic_column_weight (d : Bool) (p : QIx) (t : IncTuple 4) (hn : qCol d p t ≠ 0) : quartic_row_wt t = srcWt p := by
  have hh : qCol false p t ≠ 0 := by
    cases d
    · exact hn
    · contrapose! hn; change (if ∃ j, t.val j = 0 then 0 else qCol false p t) = 0; simp [hn]
  change quartic_row_wt t = (vecWt (p.1.val 0) + vecWt (p.1.val 1)) + genWt p.2
  rw [add_assoc]
  apply raise _ _ _ _ t hh
  intro u hu; apply raise _ _ _ _ u hu
  intro s hs
  have h := quartic_split_entry_weight p.2 (s.val 0) (s.val 1) (fun he => hs (by simp [splitForm,he]))
  funext a; simpa only [quartic_row_wt,Fin.sum_univ_two,Pi.add_apply] using congrFun h a
end E7Spin12Sp1InstantonComplex
