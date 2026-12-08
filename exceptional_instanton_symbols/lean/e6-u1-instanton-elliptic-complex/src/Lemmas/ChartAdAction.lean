import Lemmas.ChartAdInterpolation
namespace E6InstantonComplex.ChartAd
open Matrix
abbrev incl : ChartZMatrix →+* ChartMatrix := (Int.castRingHom ℂ).mapMatrix
def S (j : Fin 27) : ChartMatrix := incl (chartZS j)
def M (k : TFLabel) : ChartMatrix := incl (chartZM k)
def L := Submodule.span ℂ (Set.range M)
private lemma rem_of_quintic (j : Fin 27) (hj : 11 ≤ j.val) : rem5 (S j) = 0 := by
  have h := congrArg (LinearMap.toMatrixAlgEquiv' (R:=ℝ) (n:=Fin 27)) (chartSL_quintic j hj)
  simp only [map_add,map_nsmul,map_pow,chartZS_real] at h
  have hZ : (chartZS j)^5+4 • chartZS j=5 • (chartZS j)^3 := by
    apply Matrix.map_injective (Int.cast_injective (α:=ℝ))
    change (Int.castRingHom ℝ).mapMatrix _ = (Int.castRingHom ℝ).mapMatrix _
    simpa only [map_add,map_nsmul,map_pow] using h
  have hC := congrArg incl hZ
  simp only [map_add,map_nsmul,map_pow] at hC
  change (S j)^5+4 • S j=5 • (S j)^3 at hC
  simp only [nsmul_eq_mul,Nat.cast_ofNat] at hC
  unfold rem5; rw [←hC]; abel
private lemma trans_rem (s : ChartMatrix) (h : rem5 s = 0) : rem5 s.transpose = 0 := by
  have h' := congrArg Matrix.transpose h
  simp only [rem5,transpose_add,transpose_sub,transpose_mul,transpose_ofNat,transpose_pow,transpose_zero] at h' ⊢
  convert h' using 1; noncomm_ring
private lemma frame_eq : L = Submodule.span ℂ (Set.range chartFrameMatrix) := by
  apply le_antisymm <;> apply Submodule.span_le.mpr <;> rintro _ ⟨k,rfl⟩
  · cases k with
    | inl n => exact Submodule.subset_span ⟨.inl n,rfl⟩
    | inr n =>
      apply (Submodule.smul_mem_iff _ Complex.I_ne_zero).mp
      exact Submodule.subset_span ⟨.inr n,rfl⟩
  · cases k with
    | inl n => exact Submodule.subset_span ⟨.inl n,rfl⟩
    | inr n => exact L.smul_mem Complex.I (Submodule.subset_span (Set.mem_range_self (f:=M) (.inr n)))
def BracketCheck (j : Fin 27) (k : TFLabel) : Prop := step (S j).transpose (S j) (M k) ∈ L
private lemma stable (j : Fin 27) (h : ∀ k, BracketCheck j k) (x : ChartMatrix) (hx : x ∈ L) : step (S j).transpose (S j) x ∈ L := by
  induction hx using Submodule.span_induction with
  | mem _ he => obtain ⟨k,rfl⟩ := he; exact h k
  | zero => simp [step]
  | add x y _ _ hx hy => simpa only [step,mul_add,add_mul,add_sub_add_comm] using L.add_mem hx hy
  | smul a x _ hx => simpa only [step,Matrix.mul_smul,Matrix.smul_mul,smul_sub] using L.smul_mem a hx
private lemma acted (j : Fin 27) (hj : 11 ≤ j.val) (h : ∀ k, BracketCheck j k) (x : ChartMatrix) (hx : x ∈ L) : pp (S j).transpose*x*pp (-S j) ∈ L := by
  let u := iter (S j).transpose (S j) x
  have hu (n : ℕ) : u n ∈ L := by induction n with | zero => exact hx | succ n ih => exact stable j h _ ih
  have hn (n : ℕ) (v : ChartMatrix) (hv : v ∈ L) : (n:ChartMatrix)*v ∈ L := by rw [←nsmul_eq_mul]; exact L.toAddSubmonoid.nsmul_mem hv n
  have h1 := interpolation (S j).transpose (S j) x (trans_rem _ (rem_of_quintic j hj)) (rem_of_quintic j hj)
  apply (Submodule.smul_mem_iff L (by norm_num : (70:ℂ) ≠ 0)).mp
  rw [Algebra.smul_def,map_ofNat,←mul_assoc,←mul_assoc,h1]
  exact L.add_mem (L.add_mem (L.add_mem (L.add_mem (L.add_mem (L.add_mem (L.add_mem (L.add_mem (hu 8) (hn 12 _ (hu 7))) (hn 98 _ (hu 6))) (hn 840 _ (hu 5))) (hn 6209 _ (hu 4))) (hn 35868 _ (hu 3))) (hn 154972 _ (hu 2))) (hn 447120 _ (hu 1))) (hn 645120 _ hx)
private lemma pp_eq (s : ChartMatrix) : pp s = chartZPoly s := by simp [pp,chartZPoly,nsmul_eq_mul]
private lemma pp_trans (s : ChartMatrix) : (pp s).transpose = pp s.transpose := by simp only [pp_eq,chartZPoly,transpose_add,transpose_pow,transpose_smul,transpose_one]
theorem elementary_of_bracket (j : Fin 27) (hj : 11 ≤ j.val) (h : ∀ k, BracketCheck j k) : HasElementaryPencilAction j := by
  apply chartElementary_of_matrix j hj; intro k; dsimp only
  rw [show LinearMap.toMatrix' (chartHalfChange (chartNormalized j hj)).toLinearMap = _ from chartNormalized_matrix j hj false,show LinearMap.toMatrix' (chartHalfChange (chartNormalized j hj).symm).toLinearMap = _ from chartNormalized_matrix j hj true]
  simp only [Bool.false_eq_true,ite_false,ite_true,Matrix.transpose_smul,Matrix.smul_mul,Matrix.mul_smul]; apply Submodule.smul_mem; apply Submodule.smul_mem
  have e (s : ChartZMatrix) : (Int.castRingHom ℂ).mapMatrix (chartZPoly s) = pp (incl s) := by simp only [pp_eq,chartZPoly,map_pow,map_one,map_add,map_nsmul,incl]
  rw [e,e,map_neg,pp_trans,←frame_eq]; exact acted j hj h _ (by rw [frame_eq]; exact Submodule.subset_span (Set.mem_range_self k))
end E6InstantonComplex.ChartAd
