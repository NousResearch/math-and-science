import Lemmas.SplitModel
namespace E8E7Sp1InstantonComplex.Literal
set_option maxHeartbeats 6000000
set_option maxRecDepth 10000
theorem sl_transpose : ∀ (k p q : Fin 28), sl8PairElem (pairOf k).1 (pairOf k).2 p q = sl8PairElem (pairOf k).2 (pairOf k).1 q p := by decide +kernel
private theorem swapSign : ∀ (p q : Fin 28), (pairOf p).1 ≠ (pairOf q).1 → (pairOf p).1 ≠ (pairOf q).2 → (pairOf p).2 ≠ (pairOf q).1 → (pairOf p).2 ≠ (pairOf q).2 → invSign [(pairOf p).1,(pairOf p).2] [(pairOf q).1,(pairOf q).2] = invSign [(pairOf q).1,(pairOf q).2] [(pairOf p).1,(pairOf p).2] := by decide +kernel
theorem block_symm (s : List ℕ) (p q : Fin 28) : e7BlockB s p q = e7BlockB s q p := by
  simp only [e7BlockB,Bool.and_eq_true,bne_iff_ne]
  split_ifs <;> first | apply swapSign <;> tauto | rfl | exfalso; grind
private def adj (z : ℤ × ℤ) := (-z.1,z.2)
private theorem e7_adj (g : Fin 133) (d e : Bool) (p q : Fin 28) : e7Entry56 g (ix56 d p) (ix56 e q) = adj (e7Entry56 g (ix56 e q) (ix56 d p)) := by
  by_cases h : g.val < 7
  · cases d <;> cases e <;> by_cases hp : p=q <;> simp_all [e7Entry56,small_ix56,mod_ix56,eq_ix56,adj,eq_comm]
  by_cases h' : g.val < 63
  · let k : Fin 28 := ⟨(g.val-7)/2,by omega⟩
    have h1 := sl_transpose k p q; have h2 := sl_transpose k q p
    dsimp only [pairOf,k] at h1 h2
    cases d <;> cases e <;> simp [e7Entry56,h,h',small_ix56,mod_ix56,adj] <;> split_ifs <;> simp_all <;> ring
  · cases d <;> cases e <;> simp [e7Entry56,h,h',small_ix56,mod_ix56,adj] <;> split_ifs <;> simp [block_symm _ q p] <;> ring
private theorem cm_adj (g : Fin 136) (t d u e : Bool) (p q : Fin 28) : e7sp1Complex g (ix t d p) (ix u e q) = adj (e7sp1Complex g (ix u e q) (ix t d p)) := by
  by_cases h : g.val < 133
  · have H := e7_adj ⟨g.val,h⟩ d e p q
    cases t <;> cases u <;> simp [e7sp1Complex,h,mod_ix,div_ix,adj] at H ⊢ <;> assumption
  · cases t <;> cases d <;> cases u <;> cases e <;> simp [e7sp1Complex,h,mod_ix,div_ix,bne_iff_ne,eq_ix56,adj] <;> split_ifs <;> simp_all
private theorem ix_eta : ∀ i, ix (tneg i) (dneg i) (pairIx i) = i := by decide +kernel
private theorem flip_ix : ∀ t d p, flipIx (ix t d p) = ix (!t) (!d) p := by decide +kernel
private theorem sign_ix : ∀ t d p, bSign (ix t d p) = (if t=d then 1 else -1) := by decide +kernel
theorem compactK_skew (g : Fin 136) (i j : Fin 112) : compactK g i j = -compactK g j i := by
  rw [←ix_eta i,←ix_eta j]
  generalize tneg i = t; generalize dneg i = d; generalize pairIx i = p
  generalize tneg j = u; generalize dneg j = e; generalize pairIx j = q
  have h := matrix_reality g t d (!u) (!e) p q
  have h' := cm_adj g t d (!u) (!e) p q
  cases t <;> cases d <;> cases u <;> cases e <;> simp [compactK,flip_ix,sign_ix,adj,sc] at h h' ⊢ <;> rw [h,h'] <;> simp <;> ring
end E8E7Sp1InstantonComplex.Literal
