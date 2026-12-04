import Lemmas.StackMultiplication
namespace V7.Block.Mul
variable {k : ℕ}
/-- Use a fresh seven-register bank; u and v may be the very same register. -/
def eval (f : Fin 7 ↪ Fin k) (u v : Fin k) : Cmd k :=
  (copy u (f 4) (f 2)).seq ((copy v (f 6) (f 2)).seq ((mul.rename f).seq ((clear (f 4)).seq (clear (f 6)))))
noncomputable abbrev cell (f : Fin 7 ↪ Fin k) (m : Mem k) (a x y : List Bool) := mix f m (store a [] [] [] x [] y)
private theorem cellZero (f : Fin 7 ↪ Fin k) (m : Mem k) (he : ∀ i, m (f i) = []) : cell f m [] [] [] = m := by
  funext j; by_cases h : ∃ i, f i = j
  · obtain ⟨i,rfl⟩ := h; rw [cell,mix_get,he]; fin_cases i <;> rfl
  · simp [cell,mix,h]
private theorem cellOutside (f : Fin 7 ↪ Fin k) (m : Mem k) (a x y : List Bool) (u : Fin k) (hu : ∀ i, u ≠ f i) : cell f m a x y u = m u := by
  have h : ¬∃ i, f i = u := by rintro ⟨i,e⟩; exact hu i e.symm
  simp [cell,mix,h]
private theorem cell0 (f : Fin 7 ↪ Fin k) (m : Mem k) (a x y w : List Bool) : wr (cell f m a x y) (f 0) w = cell f m w x y := by unfold cell; rw [mix_set,wrA]
private theorem cell4 (f : Fin 7 ↪ Fin k) (m : Mem k) (a x y w : List Bool) : wr (cell f m a x y) (f 4) w = cell f m a w y := by
  unfold cell; rw [mix_set]; congr 1; funext i; fin_cases i <;> rfl
private theorem cell6 (f : Fin 7 ↪ Fin k) (m : Mem k) (a x y w : List Bool) : wr (cell f m a x y) (f 6) w = cell f m a x w := by
  unfold cell; rw [mix_set]; congr 1; funext i; fin_cases i <;> rfl
theorem evalRuns (f : Fin 7 ↪ Fin k) (u v : Fin k) (hu : ∀ i, u ≠ f i) (hv : ∀ i, v ≠ f i) (m : Mem k) (empty : ∀ i, m (f i) = []) (x y : ℕ) (hx : m u = x.bits) (hy : m v = y.bits) : Runs (eval f u v) m (42*(x.size+y.size+1)^2) (wr m (f 0) (x*y).bits) := by
  let M := cell f m
  have Z := cellZero f m empty
  have a := copyRuns u (f 4) (f 2) (hu _) (hu _) (f.injective.ne (by decide)) (M [] [] []) (by simp [M];rfl)
  have getU : M [] [] [] u = x.bits := (cellOutside f m _ _ _ _ hu).trans hx
  have get4 : M [] [] [] (f 4) = [] := by rw [show M [] [] [] = m from Z,empty]
  rw [getU,get4,List.append_nil,Nat.size_eq_bits_len,cell4] at a
  have b := copyRuns v (f 6) (f 2) (hv _) (hv _) (f.injective.ne (by decide)) (M [] x.bits []) (by simp [M];rfl)
  have getV : M [] x.bits [] v = y.bits := (cellOutside f m _ _ _ _ hv).trans hy
  have get6 : M [] x.bits [] (f 6) = [] := by simp [M];rfl
  rw [getV,get6,List.append_nil,Nat.size_eq_bits_len,cell6] at b
  have r := (mulRuns x y).embed f m
  have c := clearRuns (f 4) (M (x*y).bits x.bits y.bits)
  have cx : M (x*y).bits x.bits y.bits (f 4) = x.bits := by simp [M];rfl
  rw [cx,Nat.size_eq_bits_len,cell4] at c
  have d := clearRuns (f 6) (M (x*y).bits [] y.bits)
  have cy : M (x*y).bits [] y.bits (f 6) = y.bits := by simp [M];rfl
  rw [cy,Nat.size_eq_bits_len,cell6] at d
  have H := a.seq (b.seq (r.seq (c.seq d)))
  have E : cell f m (x*y).bits [] [] = wr m (f 0) (x*y).bits := by rw [← cell0 f m [] [] [],Z]
  rw [E] at H; change Runs _ (cell f m [] [] []) _ _ at H; rw [Z] at H
  exact H.mono (by nlinarith [Nat.zero_le (x.size*y.size)])
end V7.Block.Mul
