import Lemmas.Model
namespace E8So16InstantonComplex
private def flipG (g : Fin 120) := if g.val < 8 then 0 else let p := pairs28.getD ((g.val-8)/4) (0,1); (1 <<< p.1) ^^^ (1 <<< p.2)
private def dest (g : Fin 120) (s : ℕ) := s ^^^ flipG g
private def ActTarget (c : Bool) (k : Fin 8) (s : Fin 256) : Prop := match actFerm c k.val s.val with | none => True | some (r,_) => r = (s.val ^^^ (1 <<< k.val)) ∧ r < 256
private instance (c k s) : Decidable (ActTarget c k s) := by unfold ActTarget; split <;> infer_instance
private theorem atarget : ∀ (c : Bool) (k : Fin 8) (s : Fin 256), ActTarget c k s := by decide +kernel
private theorem qzero (u v : Bool) (a b t s : ℕ) (ha : a<8) (hb : b<8) (hs : s<256) (h : t ≠ s ^^^ ((1 <<< a) ^^^ (1 <<< b))) : quadElem u a v b t s = 0 := by
  have h1 := atarget v ⟨b,hb⟩ ⟨s,hs⟩
  unfold quadElem; split
  · rfl
  · rename_i r c hr
    simp only [ActTarget,hr] at h1
    have h2 := atarget u ⟨a,ha⟩ ⟨r,h1.2⟩
    split
    · rfl
    · rename_i y z hy
      simp only [ActTarget,hy] at h2
      have ht : y ≠ t := by intro e; apply h; rw [← e,h2.1,h1.1]; ac_rfl
      simp [ht]
private theorem pairBounds : ∀ g : Fin 120, (pairs28.getD ((g.val-8)/4) (0,1)).1<8 ∧ (pairs28.getD ((g.val-8)/4) (0,1)).2<8 := by decide +kernel
private theorem off (g : Fin 120) (t s : ℕ) (hs : s<256) (h : t ≠ dest g s) : so16FockEntry g t s = (0,0) := by
  by_cases hg : g.val < 8
  · simp [dest,flipG,hg] at h; simp [so16FockEntry,hg,h]
  · let p := pairs28.getD ((g.val-8)/4) (0,1)
    have he : t ≠ s ^^^ ((1 <<< p.1) ^^^ (1 <<< p.2)) := by simpa [dest,flipG,hg,p] using h
    have he' : t ≠ s ^^^ ((1 <<< p.2) ^^^ (1 <<< p.1)) := by rwa [Nat.xor_comm (1 <<< p.2) (1 <<< p.1)]
    obtain ⟨ha,hb⟩ := pairBounds g
    have h1 := fun c d => qzero c d p.1 p.2 t s ha hb hs he
    have h2 := fun c d => qzero c d p.2 p.1 t s hb ha hs he'
    simp [so16FockEntry,hg,p] at *; split_ifs <;> simp_all
private def fixedPair (g : Fin 120) (t s : ℕ) : Prop :=
  so16FockEntry g (t ^^^ 255) (s ^^^ 255) = (bSgn t * bSgn s * (so16FockEntry g t s).1, -(bSgn t * bSgn s * (so16FockEntry g t s).2))
private instance (g t s) : Decidable (fixedPair g t s) := inferInstanceAs (Decidable (_ = _))
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 20000 in
private theorem active : ∀ g : Fin 120, ∀ i : Fin 256, pop8 i.val % 2 = 0 → fixedPair g (dest g i.val) i.val := by decide +kernel
private theorem comp_lt (s : ℕ) (hs : s<256) : s ^^^ 255 < 256 := Nat.xor_lt_two_pow (n:=8) hs (by decide)
theorem fock_conjugate (g : Fin 120) (t s : ℕ) (hs : s<256) (he : pop8 s % 2 = 0) :
  so16FockEntry g (t ^^^ 255) (s ^^^ 255) = (bSgn t * bSgn s * (so16FockEntry g t s).1, -(bSgn t * bSgn s * (so16FockEntry g t s).2)) := by
  by_cases h : t = dest g s
  · subst t; exact active g ⟨s,hs⟩ he
  · have hh : t ^^^ 255 ≠ dest g (s ^^^ 255) := by
      intro eq; apply h
      calc t = (t ^^^ 255) ^^^ 255 := (Nat.xor_xor_cancel_right ..).symm
           _ = dest g (s ^^^ 255) ^^^ 255 := by rw [eq]
           _ = dest g s := by unfold dest; rw [Nat.xor_right_comm s 255, Nat.xor_xor_cancel_right]
    rw [off g t s hs h,off g _ _ (comp_lt s hs) hh]; simp
end E8So16InstantonComplex
