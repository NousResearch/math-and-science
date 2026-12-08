import Lemmas.TraceSparseGram
namespace E6InstantonComplex
def tfLabelAt (n : ℕ) : TFLabel := if h : n < 52 then .inl ⟨n,h⟩ else .inr ⟨(n-52)%27,Nat.mod_lt _ (by decide)⟩
def TFGramBlock (b : ℕ) : Prop := ∀ n : Fin 8, ∀ j : TFLabel, let i := tfLabelAt (8*b+n.val); tfDot (tfRows i) j = 4*tfG i j
macro "tf_block" : tactic => `(tactic| (intro n; fin_cases n <;> decide +kernel))
lemma tfFullGram (hb : ∀ b : Fin 10, TFGramBlock b.val) (i j : TFLabel) : inner ℝ (tfPrimal i) (tfPrimal j) = (tfG i j : ℝ) := by
  have sur : ∀ i : TFLabel, ∃ b : Fin 10, ∃ n : Fin 8, tfLabelAt (8*b.val+n.val) = i := by decide +kernel
  obtain ⟨b,n,rfl⟩ := sur i
  have h := tfDot_inner (tfLabelAt (8*b.val+n.val)) j
  rw [hb b n j,Int.cast_mul] at h; norm_num at h; exact h.symm
end E6InstantonComplex
