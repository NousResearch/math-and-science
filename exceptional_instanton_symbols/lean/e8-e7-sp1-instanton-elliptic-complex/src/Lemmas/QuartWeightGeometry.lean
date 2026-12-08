import Lemmas.QuartWeightsData
namespace E8E7Sp1InstantonComplex.QuartWeights
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
def matD := eval% cells true
def matF := eval% cells false
private lemma md : cells true = matD := by decide +kernel
private lemma mf : cells false = matF := by decide +kernel
def gg (d : Bool) (r : Cell) := (r.1.length == (if d then 2 else 0)) && (r.1.length+r.2.1.length == 8) && decide (r.1.Pairwise (· ≥ ·)) && decide (r.2.1.Pairwise (· ≥ ·))
private lemma norms (d : Bool) : (cells d).all (gg d) = true := by cases d; rw [mf]; decide +kernel; rw [md]; decide +kernel
private lemma valNorm {d r} (h : r ∈ cells d) : normalCell (if d then 2 else 0) r ∧ good d r := by
  have t := List.all_eq_true.mp (norms d) r h
  simp only [gg,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at t
  refine ⟨⟨t.1.1.1,t.1.1.2,t.1.2,t.2⟩,?_⟩
  cases d; exact Or.inl ⟨rfl,t.1.1.2.le⟩; exact Or.inr ⟨t.1.1.1,by have := t.1.1.1; have := t.1.1.2; simp at *; omega⟩
def keyD := eval% matD.map cellRep
def keyF := eval% matF.map cellRep
private lemma kde : matD.map cellRep = keyD := by decide +kernel
private lemma kfe : matF.map cellRep = keyF := by decide +kernel
private lemma ndD : keyD.Nodup := by decide +kernel
private lemma ndF : keyF.Nodup := by decide +kernel
theorem cells_geometry (d : Bool) : (cells d).Nodup ∧ ∀ r ∈ cells d, normalCell (if d then 2 else 0) r ∧ good d r := by
  refine ⟨List.Nodup.of_map cellRep ?_, fun _ hr => valNorm hr⟩
  cases d; rw [mf,kfe]; exact ndF; rw [md,kde]; exact ndD
end E8E7Sp1InstantonComplex.QuartWeights
