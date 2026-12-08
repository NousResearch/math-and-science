import Lemmas.RotationRawRecovery
import Lemmas.RotationChangeBasis
namespace F4InstantonComplex.RotCert
open FrameCert
def mixedR (u n : ℕ) := wt (prod u n) (if sl n=cyc (sl u) then 1 else -1)
def commR (p u n : ℕ) := bindR (prod u n) (prod p) ++ wt (bindR (prod p n) (prod u)) (-1)
lemma comm_check : ∀ i j : Fin 26, 2 ≤ i.val → 2 ≤ j.val → (j.val-2)/8 ≠ (i.val-2)/8 → fast (commR (cyc (sl (i.val+1))) (i.val+1) (j.val+1) ++ wt (mixedR (i.val+1) (j.val+1)) (-1)) = true := by decide +kernel
private lemma ev_nested (p u n : Fin 27) : ev (bindR (prod u n) (prod p)) = (4:ℝ) • coordJordan (ac (raw p)) (coordJordan (ac (raw u)) (ac (raw n))) := by
  rw [ev_bind ((2:ℝ) • coordJordan (ac (raw p))) _ _ (fun x hx => ev_prod p ⟨x.1,ok_prod u n x hx⟩),ev_prod]; norm_num [smul_smul]
private theorem sub_ex (X Y : Albert) : EX (X.sub Y) = EX X - EX Y := by
  apply Prod.ext
  · simp [EX,Albert.sub,jtrace]; ring
  · ext i; change _ = (EX X).2 i - (EX Y).2 i; dsimp [EX,Albert.sub]; split_ifs <;> ring
private theorem nested_j (p u n : Fin 27) : coordJordan (ac (raw p)) (coordJordan (ac (raw u)) (ac (raw n))) = EX (jmul (ra (raw p)) (jmul (ra (raw u)) (ra (raw n)))) := by change EX (jmul (DX (EX _)) (DX (EX (jmul (DX (EX _)) (DX (EX _)))))) = _; simp only [DX_EX]
theorem der_cast (p u n : Fin 27) : (4:ℝ) • EX (jderiv (ra (raw p)) (ra (raw u)) (ra (raw n))) = ev (commR p u n) := by
  unfold commR; rw [ev_append,ev_wt,ev_nested,ev_nested,nested_j,nested_j]; simp only [jderiv,sub_ex,Int.cast_neg,Int.cast_one,neg_one_smul,sub_eq_add_neg,smul_add,smul_neg]
theorem mixed_comm (i j : Fin 26) (hi : 2 ≤ i.val) (hm : mixedSlot i j) : ev (mixedR (i.val+1) (j.val+1)) = (4:ℝ) • EX (jderiv (ra (raw (cyc (sl (i.val+1))))) (ra (raw (i.val+1))) (ra (raw (j.val+1)))) := by
  have h := fast_sound _ (comm_check i j hi hm.1 hm.2); rw [ev_append,ev_wt] at h
  have hd := der_cast (⟨cyc (sl (i.val+1)),by unfold cyc; omega⟩ : Fin 27) ⟨i.val+1,by omega⟩ ⟨j.val+1,by omega⟩
  exact (sub_eq_zero.mp (by simpa only [Int.cast_neg,Int.cast_one,neg_one_smul,sub_eq_add_neg] using h)).symm.trans hd.symm
end F4InstantonComplex.RotCert
