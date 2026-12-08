import Lemmas.RotationColumnIngredients
import Lemmas.RotationMixedRaw
namespace F4InstantonComplex.RotCert
open FrameCert
private lemma slotRA (i : Fin 26) (hi : 2 ≤ i.val) : ra (raw (i.val+1)) = toAlbert (eVec i) := by have h := congrArg DX (raw_slot i hi); simpa only [ac,DX_EX,DX_zero] using h
private lemma trmix0 : ∀ i j : Fin 26, 2 ≤ i.val → 2 ≤ j.val → (j.val-2)/8 ≠ (i.val-2)/8 → (qr (mixedR (i.val+1) (j.val+1))).a = 0 ∧ (qr (mixedR (i.val+1) (j.val+1))).b = 0 ∧ (qr (mixedR (i.val+1) (j.val+1))).c = 0 := by decide +kernel
private lemma pivot (i : Fin 26) : ra (raw (cyc (sl (i.val+1)))) = (if i.val<10 then (⟨0,1,0,0,0,0⟩ : Albert) else if i.val<18 then ⟨0,0,1,0,0,0⟩ else ⟨1,0,0,0,0,0⟩) := by
  split_ifs with h h'
  · have hh : cyc (sl (i.val+1)) = 1 := by dsimp [sl,cyc]; omega
    rw [hh]; simp [ra,raw,δ]; refine ⟨?_,?_,?_⟩ <;> funext j <;> simp [show 3 + j.val ≠ 1 by omega,show 11 + j.val ≠ 1 by omega,show 19 + j.val ≠ 1 by omega]
  · have hh : cyc (sl (i.val+1)) = 2 := by dsimp [sl,cyc]; omega
    rw [hh]; simp [ra,raw,δ]; refine ⟨?_,?_,?_⟩ <;> funext j <;> simp [show 3 + j.val ≠ 2 by omega,show 11 + j.val ≠ 2 by omega,show 19 + j.val ≠ 2 by omega]
  · have hh : cyc (sl (i.val+1)) = 0 := by dsimp [sl,cyc]; omega
    rw [hh]; simp [ra,raw,δ]; rfl
theorem raw_mixed (i j : Fin 26) (hi : 2 ≤ i.val) (hm : mixedSlot i j) : ev (mixedR (i.val+1) (j.val+1)) = (0,mixedColumn i j) := by
  have E := mixed_comm i j hi hm
  have H := trmix0 i j hi hm.1 hm.2
  apply Prod.ext
  · rw [← ac_qr]; simp [ac,ra,EX,jtrace,H.1,H.2.1,H.2.2]
  · rw [E,slotRA i hi,slotRA j hm.1,pivot]
    change (4:ℝ) • (EX (jderiv _ _ _)).2 = (4:ℕ) • (EX (jderiv _ _ _)).2
    exact Nat.cast_smul_eq_nsmul ℝ 4 _
end F4InstantonComplex.RotCert
