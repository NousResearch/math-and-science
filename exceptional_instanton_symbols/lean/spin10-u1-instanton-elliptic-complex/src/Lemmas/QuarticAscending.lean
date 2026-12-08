import Lemmas.QuarticOrbit
namespace Spin10InstantonComplex.QOrbit
private def dropSlot {k : ℕ} (t : IncTuple (k+1)) (i : Fin (k+1)) : IncTuple k :=
  ⟨t.1 ∘ i.succAbove, t.2.comp (Fin.strictMono_succAbove i)⟩
private theorem drop_swap {k : ℕ} (t : IncTuple (k+2)) (i : Fin (k+2)) (j : Fin (k+1)) :
    dropSlot (dropSlot t (i.succAbove j)) (j.predAbove i) = dropSlot (dropSlot t i) j := by
  apply Subtype.ext; funext a
  exact congrArg t.1 (Fin.succAbove_succAbove_succAbove_predAbove i j a)
private theorem sign_swap {n : ℕ} (i : Fin (n+1)) (j : Fin n) :
    (-1 : ℂ)^((i.succAbove j).val+(j.predAbove i).val) = -(-1 : ℂ)^(i.val+j.val) := by
  by_cases hj : j.castSucc < i
  · have hs : i.val+j.val = (i.succAbove j).val+(j.predAbove i).val+1 := by
      simp [Fin.succAbove, Fin.predAbove, hj]
      have h' : j.val < i.val := hj
      omega
    rw [hs, pow_succ]; ring
  · have hs : (i.succAbove j).val+(j.predAbove i).val = (i.val+j.val)+1 := by
      simp [Fin.succAbove, Fin.predAbove, hj]
      omega
    rw [hs, pow_succ]; ring
private theorem cwedge_square (k : ℕ) (x : CV) (w : CF k) : cwedge (k+1) x (cwedge k x w) = 0 := by
  classical
  funext t
  let f : Fin (k+2) × Fin (k+1) → ℂ := fun ⟨i,j⟩ =>
    (-1:ℂ)^(i.val+j.val) * x (t.val i) * x (t.val (i.succAbove j)) * w (dropSlot (dropSlot t i) j)
  have hz : ∑ p, f p = 0 := by
    apply Finset.sum_involution (fun p _ => (p.1.succAbove p.2, p.2.predAbove p.1))
    · rintro ⟨i,j⟩ _
      dsimp only [f]
      rw [drop_swap, Fin.succAbove_succAbove_predAbove, sign_swap]
      ring
    · rintro ⟨i,j⟩ _ _ he
      exact Fin.succAbove_ne i j (congrArg Prod.fst he)
    all_goals simp [Fin.succAbove_succAbove_predAbove, Fin.predAbove_predAbove_succAbove]
  rw [Fintype.sum_prod_type] at hz
  change (∑ i : Fin (k+2), (-1:ℂ)^i.val * x (t.val i) * (∑ j : Fin (k+1), (-1:ℂ)^j.val * x (t.val (i.succAbove j)) * w (dropSlot (dropSlot t i) j))) = 0
  simpa only [f, pow_add, Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm] using hz
private theorem cwedge_swap (k : ℕ) (x y : CV) (v : CF k) : cwedge (k+1) x (cwedge k y v) = -cwedge (k+1) y (cwedge k x v) := by
  have addL (n : ℕ) (u : CF n) : cwedge n (x+y) u = cwedge n x u + cwedge n y u := (cwedgeFirst n u).map_add x y
  have h := cwedge_square k (x+y) v
  simp only [addL,map_add,cwedge_square,zero_add,add_zero] at h
  exact eq_neg_of_add_eq_zero_left h
private theorem tail_step (n : ℕ) (i : Fin 32) (g : tailIdx n) : wTailC (n+1) (i,g) = cwedge (n+2) (axis i) (wTailC n g) := funext (wedgeZ_cast (n+2) i (walshZ n g))
private theorem tail_two (a b : Fin 32) (g : tailIdx 0) : wTailC 2 (a,b,g) = cwedge 3 (axis a) (cwedge 2 (axis b) (wTailC 0 g)) :=
  (tail_step 1 a (b,g)).trans (congrArg (cwedge 3 (axis a)) (tail_step 0 b g))
theorem tail_repeat (a : Fin 32) (g : tailIdx 0) : wTailC 2 (a,a,g) = 0 :=
  (tail_two a a g).trans (cwedge_square 2 _ _)
theorem tail_swap (a b : Fin 32) (g : tailIdx 0) : wTailC 2 (a,b,g) = - wTailC 2 (b,a,g) :=
  (tail_two a b g).trans ((cwedge_swap 2 _ _ _).trans (congrArg Neg.neg (tail_two b a g).symm))
theorem weightTail_swap (a b : Fin 32) (g : tailIdx 0) : weightTail 2 (a,b,g) = weightTail 2 (b,a,g) := Nat.add_left_comm _ _ _
/-- Each packed quartic block is spanned by the columns whose two wedge indices increase. -/
theorem block_ascending (w : ℕ) : block w = space 2 {g | g.1 < g.2.1 ∧ weightTail 2 g = w} := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨a,b,g⟩,hw,rfl⟩
    rcases lt_trichotomy a b with hab | rfl | hba
    · exact Submodule.subset_span ⟨(a,b,g),⟨hab,hw⟩,rfl⟩
    · rw [tail_repeat a g]; exact Submodule.zero_mem _
    · rw [tail_swap a b g]; apply Submodule.neg_mem
      exact Submodule.subset_span ⟨(b,a,g),⟨hba,(weightTail_swap b a g).trans hw⟩,rfl⟩
  · apply Submodule.span_mono
    exact Set.image_mono fun _ h => h.2
end Spin10InstantonComplex.QOrbit
