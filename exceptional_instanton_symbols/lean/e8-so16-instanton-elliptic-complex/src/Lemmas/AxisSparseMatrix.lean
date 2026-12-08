import Lemmas.XorCoordinates
namespace E8So16InstantonComplex
private def gp (g : Fin 120) := pairs28.getD ((g.val-8)/4) (0,1)
private def flips (g : Fin 120) := if g.val < 8 then 0 else (1 <<< (gp g).1) ^^^ (1 <<< (gp g).2)
def symJump (g : Fin 120) := flips g ^^^ 255
def symRow (g : Fin 120) (s : ℕ) := s ^^^ symJump g
def symEntry (g : Fin 120) (r s : ℕ) : ℤ := bSgn r * splitOp g (r ^^^ 255) s
def symVal (g : Fin 120) (s : ℕ) := symEntry g (symRow g s) s
private def AT (c : Bool) (k : Fin 8) (s : Fin 256) : Prop := match actFerm c k.val s.val with | none => True | some (r,_) => r = (s.val ^^^ (1 <<< k.val)) ∧ r < 256
private instance (c k s) : Decidable (AT c k s) := by unfold AT; split <;> infer_instance
private theorem atOK : ∀ (c : Bool) (k : Fin 8) (s : Fin 256), AT c k s := by decide +kernel
private theorem qoff (u v : Bool) (a b t s : ℕ) (ha : a<8) (hb : b<8) (hs : s<256) (h : t ≠ s ^^^ ((1 <<< a) ^^^ (1 <<< b))) : quadElem u a v b t s = 0 := by
  have h1 := atOK v ⟨b,hb⟩ ⟨s,hs⟩
  unfold quadElem; split
  · rfl
  · rename_i r c hr
    simp only [AT,hr] at h1
    have h2 := atOK u ⟨a,ha⟩ ⟨r,h1.2⟩
    split
    · rfl
    · rename_i y z hy
      simp only [AT,hy] at h2
      have ht : y ≠ t := by intro e; apply h; rw [← e,h2.1,h1.1]; ac_rfl
      simp [ht]
private theorem bounds : ∀ g : Fin 120, (gp g).1<8 ∧ (gp g).2<8 := by decide +kernel
private theorem spOff (g : Fin 120) (t s : ℕ) (hs : s<256) (h : t ≠ s ^^^ flips g) : splitOp g t s = 0 := by
  by_cases hg : g.val < 8
  · simp [flips,hg] at h; simp [splitOp,hg,h]
  · have he : t ≠ s ^^^ ((1 <<< (gp g).1) ^^^ (1 <<< (gp g).2)) := by simpa [flips,hg] using h
    have he' : t ≠ s ^^^ ((1 <<< (gp g).2) ^^^ (1 <<< (gp g).1)) := by rwa [Nat.xor_comm (1 <<< (gp g).2)]
    obtain ⟨ha,hb⟩ := bounds g
    have h1 := fun c d => qoff c d (gp g).1 (gp g).2 t s ha hb hs he
    have h2 := fun c d => qoff c d (gp g).2 (gp g).1 t s hb ha hs he'
    unfold splitOp; simp only [hg,ite_false]; split <;> first | apply h1 | apply h2
lemma symEntry_rule (g : Fin 120) (r s : ℕ) (hs : s < 256) : symEntry g r s = if r = symRow g s then symVal g s else 0 := by
  split_ifs with h
  · subst r; rfl
  · have hn : r ^^^ 255 ≠ s ^^^ flips g := by
      intro he; apply h
      rw [symRow,symJump,← Nat.xor_assoc,← he,Nat.xor_xor_cancel_right]
    simp [symEntry,spOff g _ _ hs hn]
lemma symMask_lt : ∀ i : Fin 128, splitMask i < 256 := by decide +kernel
end E8So16InstantonComplex
