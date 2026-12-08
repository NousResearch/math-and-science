import Lemmas.SplitRankForward
import Lemmas.SplitRankBackward
namespace F4Sp3Sp1InstantonComplex
namespace C3Sparse
open ZRows
def decodePt (i : Fin 644) : Fin 3 → U := ![Fin.ofNat 28 (piv i/1024),Fin.ofNat 28 (piv i%1024/32),Fin.ofNat 28 (piv i%32)]
set_option maxRecDepth 8192
private lemma dlt : ∀ i, decodePt i 0 < decodePt i 1 ∧ decodePt i 1 < decodePt i 2 := by decide +kernel
def tPivot (i : Fin 644) : IncTuple 3 := ⟨decodePt i,Fin.strictMono_iff_lt_succ.mpr (by intro j; fin_cases j; exact (dlt i).1; exact (dlt i).2)⟩
lemma keyPv : ∀ i, tripleKey (tPivot i) = piv i := by decide +kernel
lemma pullComb {A B I J : Type} {v : I → A → ℤ} {w : J → A → ℤ} (h : Combinations v w) (key : B → A) : Combinations (fun i b => v i (key b)) (fun j b => w j (key b)) := by
 intro i; obtain ⟨d,l,hd,hl⟩ := h i; exact ⟨d,l,hd,fun b => hl (key b)⟩
lemma lower_zero (l : Row ℕ) (k n : ℕ) (h : l.all (fun q => decide (k ≤ q.1))) (hn : n < k) : val l n = 0 := by
 induction l with
 | nil => rfl
 | cons q l ih =>
   rcases q with ⟨s,z⟩
   rw [List.all_cons,Bool.and_eq_true_iff] at h
   have hs : k ≤ s := of_decide_eq_true h.1
   rw [valCons,ih h.2,ite_eq_right (by omega : s ≠ n),zero_add]
end C3Sparse
open ZRows C3Sparse
theorem three_generator_cert : ZRows.Certificate zThree 644 := by
 have eqr : zThree = fun p t => val (rows p) (tripleKey t) := funext fun p => funext (rows_spec p)
 rw [eqr]
 refine ⟨fun i t => val (wrow i) (tripleKey t),tPivot,?_,?_,pullComb forward_combo tripleKey,pullComb backward_combo tripleKey⟩
 · intro i; change val (wrow i) (tripleKey (tPivot i)) ≠ 0; rw [keyPv]; exact of_decide_eq_true (Bool.and_eq_true_iff.mp (hpivot i)).1
 · intro i j h; change val (wrow j) (tripleKey (tPivot i)) = 0; rw [keyPv]; exact lower_zero _ _ _ (Bool.and_eq_true_iff.mp (hpivot j)).2 (piv_strict h)
end F4Sp3Sp1InstantonComplex
