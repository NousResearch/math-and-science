import Lemmas.OrdActiveMatching
open scoped Classical
noncomputable section
private theorem ordRename (a b : Fin 3) (hab : a ≠ b) : ∃ e : Equiv.Perm (Fin 3), e a = 0 ∧ e b = 1 := by
  let f := Equiv.swap a 0
  let g := Equiv.swap (f b) 1
  have fa : f a = 0 := Equiv.swap_apply_left ..
  have fb : f b ≠ 0 := fun h => hab (f.injective (fa.trans h.symm))
  exact ⟨f.trans g,by simp [fa,g,Equiv.swap_apply_of_ne_of_ne fb.symm (by decide : (0:Fin 3) ≠ 1)],Equiv.swap_apply_left ..⟩
theorem icoOrdMatchingLoss {n : ℕ} (G : SimpleGraph (Fin n)) (c : Fin n → Fin 3) (R : Finset (Fin n)) (D η : ℝ) (hD : 0 ≤ D) (hη : 0 < η) (hf : icoFree G) (hed : ∀ v ∉ R, icoEdDeg G c v ≤ D) (hbig : ∀ i, 12*(⌊D⌋₊+1) < (icoPart c i \ R).card) (a b : Fin 3) (hab : a ≠ b) : let A := icoPart c a \ R; let B := icoPart c b \ R; η*n ≤ (icoOrdDS G B B : ℝ) → ∃ T ⊆ A, (∀ v ∈ T, (T.filter (G.Adj v)).card ≤ 1) ∧ (icoOrdDS G A A : ℝ) ≤ icoOrdDS G T T + (10+32/η)*D := by
  intro A B hact
  obtain ⟨e,ea,eb⟩ := ordRename a b hab
  let c' := fun v => e (c v)
  have part (i : Fin 3) : icoPart c' (e i) = icoPart c i := by ext v; simp [icoPart,c']
  have part' (i : Fin 3) : icoPart c' i = icoPart c (e.symm i) := by simpa using part (e.symm i)
  have hbig' (i : Fin 3) : 12*(⌊D⌋₊+1) < (icoPart c' i \ R).card := by rw [part']; exact hbig _
  have hed' (v : Fin n) (hv : v ∉ R) : icoEdDeg G c' v ≤ D := by simpa [icoEdDeg,c'] using hed v hv
  have hh := icoOrdActiveMatching G c' R D hf hed' hbig'
  dsimp only at hh
  have pa : icoPart c' 0 = icoPart c a := ea ▸ part a
  have pb : icoPart c' 1 = icoPart c b := eb ▸ part b
  rw [pa,pb] at hh
  obtain ⟨T,ht,hm,hw⟩ := hh
  refine ⟨T,ht,hm,?_⟩
  have hA := icoOrdClassSparse G c' R D hf hed' hbig' 0 1 2 (by decide) (by decide) (by decide) A (by rw [pa])
  have hn := A.card_le_univ; simp only [Fintype.card_fin] at hn
  have cap : (icoOrdDS G A A : ℝ) ≤ 4*n := by exact_mod_cast hA.trans (Nat.mul_le_mul_left 4 hn)
  have posn : (0:ℝ) < n := by have H := hbig a; have H' := (icoPart c a\R).card_le_univ; simp only [Fintype.card_fin] at H'; exact_mod_cast (show 0<n by omega)
  have posb := lt_of_lt_of_le (mul_pos hη posn) hact
  have wh : (icoOrdDS G A A : ℝ)*icoOrdDS G B B ≤ (icoOrdDS G T T + 10*(⌊D⌋₊:ℝ))*icoOrdDS G B B + 8*(⌊D⌋₊:ℝ)*icoOrdDS G A A := by exact_mod_cast hw
  have f := Nat.floor_le hD
  have hterm : 8*(⌊D⌋₊:ℝ)*icoOrdDS G A A ≤ (32/η)*D*icoOrdDS G B B := by
    have H := mul_le_mul_of_nonneg_left hact (by positivity : 0 ≤ (32/η)*D)
    have eq : (32/η)*D*(η*n) = 32*D*n := by field_simp
    rw [eq] at H
    apply le_trans _ H
    nlinarith only [mul_le_mul_of_nonneg_right f (by positivity : 0 ≤ (icoOrdDS G A A : ℝ)),mul_le_mul_of_nonneg_left cap hD]
  apply (le_of_mul_le_mul_right _ posb)
  nlinarith only [wh,hterm,mul_le_mul_of_nonneg_right f posb.le]
