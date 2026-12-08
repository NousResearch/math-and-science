import Lemmas.QuarticBlocks
import Lemmas.QuarticOrbitCount
namespace E8So16InstantonComplex
private def out (x : ℕ) : ℕ := if x=0 ∨ x=4 then 1 else 0
private def inn (x : ℕ) : ℕ := x%2
private def rdev (x : ℕ) : ℕ := if x=1 then 0 else 1
private def eqc (a b : ℕ) : ℕ := if a=b then 1 else 0
private theorem localB : ∀ a b : Fin 2, ∀ g : Fin 3, let x := a.val+b.val+g.val; out x ≤ rdev g.val ∧ 2*out x+inn x ≤ eqc a.val b.val+rdev g.val := by decide +kernel
private def ct {n} (f : Fin n → ℕ) := ∑ i, f i
private lemma stats {n} (s : QuarticTag) (w : Fin n → Fin 5) : (quarticTag n s w).outer = s.outer + ct (fun i => out (w i).val) ∧ (quarticTag n s w).inner = s.inner + ct (fun i => inn (w i).val) := by
  induction n generalizing s with
  | zero => simp [quarticTag,ct]
  | succ n ih =>
    obtain ⟨ho,hi⟩ := ih (quarticStep s (w 0)) (fun i => w i.succ)
    simp only [quarticTag,ho,hi,ct,Fin.sum_univ_succ] at *
    generalize hg : w 0 = t
    fin_cases t <;> simp [quarticStep,out,inn,Nat.add_assoc]
private theorem rg : ∀ g : Fin 120, ct (fun i => rdev (quarticRelMass g i).val) ≤ 2 ∧ ct (fun i => (quarticRelMass g i).val) % 2 = 0 := by decide +kernel
private theorem axeven : ∀ a : Fin 128, ct (qbit a) % 2 = 0 := by decide +kernel
set_option maxHeartbeats 6000000 in
private theorem pairbound : ∀ a b : Fin 128, a < b → ct (fun i => eqc (qbit a i) (qbit b i)) ≤ 6 := by decide +kernel
private theorem sumpar {n} (f : Fin n → ℕ) : ct (fun i => inn (f i)) % 2 = ct f % 2 := by
  induction n with
  | zero => simp [ct]
  | succ n ih =>
    have he := ih (fun i => f i.succ)
    simp only [ct,Fin.sum_univ_succ,inn] at *
    omega
private theorem valid_tag (s : QuarticTag) (h1 : s.outer ≤ 2) (h2 : 2*s.outer+s.inner ≤ 8) (h3 : s.inner%2=0) : quarticOrbitValue s ≠ 0 := by
  have chk : ∀ a : Fin 3, ∀ b : Fin 9, ∀ p : Bool, 2*a.val+b.val ≤ 8 → b.val%2=0 → quarticOrbitValue ⟨a.val,b.val,p⟩ ≠ 0 := by decide +kernel
  exact chk ⟨s.outer,by omega⟩ ⟨s.inner,by omega⟩ s.negOdd h2 h3
lemma quarticColumn_predict_ne (c : QuarticColumn) : quarticPredict (quarticColWeight c) ≠ 0 := by
  let a := c.1.val.1
  let b := c.1.val.2
  let g := c.2
  let w := quarticColWeight c
  let s := quarticTag 8 ⟨0,0,false⟩ w
  have hlocal (i : Fin 8) := localB ⟨qbit a i,Nat.mod_lt _ (by decide)⟩ ⟨qbit b i,Nat.mod_lt _ (by decide)⟩ (quarticRelMass g i)
  have ho : ct (fun i => out (w i).val) ≤ ct (fun i => rdev (quarticRelMass g i).val) := Finset.sum_le_sum (fun i _ => (hlocal i).1)
  have hs : (∑ i, (2*out (w i).val + inn (w i).val)) ≤ ∑ i, (eqc (qbit a i) (qbit b i) + rdev (quarticRelMass g i).val) := Finset.sum_le_sum (fun i _ => (hlocal i).2)
  simp only [Finset.sum_add_distrib,← Finset.mul_sum] at hs
  change 2*ct (fun i => out (w i).val) + ct (fun i => inn (w i).val) ≤ ct (fun i => eqc (qbit a i) (qbit b i)) + ct (fun i => rdev (quarticRelMass g i).val) at hs
  have hp := sumpar (fun i => (w i).val)
  change ct (fun i => inn (w i).val)%2 = ct (fun i => (w i).val)%2 at hp
  have hv : ct (fun i => (w i).val) = ct (qbit a)+ct (qbit b)+ct (fun i => (quarticRelMass g i).val) := by simp [ct,w,quarticColWeight,a,b,g,Finset.sum_add_distrib]
  have heq := pairbound a b c.1.2
  have ⟨hr,hrp⟩ := rg g
  have ha := axeven a
  have hb := axeven b
  obtain ⟨hO,hI⟩ := stats (⟨0,0,false⟩ : QuarticTag) w
  change s.outer = 0 + ct (fun i => out (w i).val) at hO
  change s.inner = 0 + ct (fun i => inn (w i).val) at hI
  change quarticOrbitValue s ≠ 0
  apply valid_tag
  · rw [hO]; omega
  · rw [hO,hI]; omega
  · rw [hI]; omega
theorem quartic_rank_outside (d : Bool) (w : Weight 4) (h : quarticPredict w = 0) : ((quarticBlockZ d w).map (Int.cast : ℤ → ℂ)).rank = 0 := by
  let _ : IsEmpty (QuarticFiber w) := ⟨fun c => quarticColumn_predict_ne c.val (by rw [c.2]; exact h)⟩
  exact Nat.eq_zero_of_le_zero (((quarticBlockZ d w).map (Int.cast : ℤ → ℂ)).rank_le_card_width.trans_eq Fintype.card_eq_zero)
end E8So16InstantonComplex
