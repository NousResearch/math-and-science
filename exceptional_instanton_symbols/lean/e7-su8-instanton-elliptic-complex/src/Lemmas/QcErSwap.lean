import Lemmas.QcErMove
namespace E7Su8InstantonComplex
private def walk : ℕ → ℕ → Fin 8 → Fin 8
| 0,_,i => i
| f+1,k,i => if k ≤ 1 then i else walk f (k/2) (qcMove8 (k%2==1) i)
private def act : ℕ → ℕ → Fin 70 → Fin 70
| 0,_,i => i
| f+1,k,i => if k ≤ 1 then i else AxisMove (k%2==1) (act f (k/2) i)
private def word (i j : Fin 8) := ([1,43685,132114,132130,132162,132226,1541,258,43685,1,43669,133156,133188,133252,1545,260,132114,43669,1,43605,135240,135304,1553,264,132130,133156,43605,1,43349,139408,1569,272,132162,133188,135240,43349,1,42325,1601,288,132226,133252,135304,139408,42325,1,1665,320,1541,1545,1553,1569,1601,1665,1,3,258,260,264,272,288,320,3,1] : List ℕ).getD (i.val*8+j.val) 1
private theorem word_ok : ∀ i j k, walk 18 (word i j) k = Equiv.swap i j k := by decide +kernel
private theorem fix : ∀ (i j : Fin 8), (i.val<4 ↔ j.val<4) → act 18 (word i j) 0 = 0 := by decide +kernel
private theorem stable (w : QcWeight) (i : Fin 70) (n b : ℕ) : qcER (w ∘ walk n b) (act n b i) = qcER w i := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih =>
    by_cases h : b ≤ 1
    · have he : walk (n+1) b = id := by funext i; simp [walk,h]
      rw [he]; simp [act,h]
    · have he : walk (n+1) b = walk n (b/2) ∘ qcMove8 (b%2==1) := by funext i; simp [walk,h]
      rw [he]; simp only [act,ite_eq_right h]; exact (qc_er_generator (b%2==1) (w ∘ walk n (b/2)) _).trans (ih _)
theorem qc_er_swap (a b : Fin 8) (h : a.val<4 ↔ b.val<4) (w : QcWeight) : qcER (w ∘ Equiv.swap a b) 0 = qcER w 0 := by
  have hh := stable w 0 18 (word a b); rw [fix _ _ h, funext (word_ok a b)] at hh; exact hh
end E7Su8InstantonComplex
