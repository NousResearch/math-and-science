import Lemmas.BigDelEchelon
namespace E8So16InstantonComplex.BigDel
open QuarticSparse Sparse
/-- Integer radix evaluation; coefficients are signed. -/
def kr (B : ℤ) : List ℤ → ℤ | [] => 0 | x::xs => x + B*kr B xs
lemma kr_zero {B : ℤ} (pos : 0 < B) (xs : List ℤ) (bound : ∀ a ∈ xs, -B < a ∧ a < B) (h : kr B xs = 0) : ∀ a ∈ xs, a = 0 := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have hb := bound a List.mem_cons_self
    change a + B * kr B xs = 0 at h
    have hz : kr B xs = 0 := by
      by_contra hn; rcases lt_or_gt_of_ne hn with hn|hn
      · have hk : kr B xs ≤ -1 := by omega
        have e := mul_le_mul_of_nonneg_left hk pos.le; linarith
      · have hk : 1 ≤ kr B xs := by omega
        have e := mul_le_mul_of_nonneg_left hk pos.le; linarith
    have ha : a=0 := by simpa [hz] using h
    intro b hb'; rcases List.mem_cons.mp hb' with rfl|hb'; exact ha; exact ih (fun c hc => bound c (List.mem_cons_of_mem _ hc)) hz _ hb'
def krf (B : ℤ) (n : ℕ) (f : ℕ → ℤ) := kr B ((List.range n).map f)
lemma kr_linear (B : ℤ) (n : ℕ) (f g : ℕ → ℤ) (a b : ℤ) : krf B n (fun i => a*f i + b*g i) = a*krf B n f + b*krf B n g := by
  suffices hh : ∀ l : List ℕ, kr B (l.map fun i => a*f i + b*g i) = a*kr B (l.map f) + b*kr B (l.map g) from hh _
  intro l; induction l with | nil => simp [kr] | cons j l ih => simp only [List.map_cons,kr,ih]; ring
lemma kr_axpy {B : ℤ} (pos : 0 < B) (n) (f g p : ℕ → ℤ) (a b d : ℤ)
    (bound : ∀ i < n, -B < a*f i+b*g i-d*p i ∧ a*f i+b*g i-d*p i < B)
    (h : a*krf B n f + b*krf B n g = d*krf B n p) : ∀ i < n, a*f i+b*g i=d*p i := by
  let z := fun i => a*f i + b*g i - d*p i
  have hz : krf B n z = 0 := by
    have he := kr_linear B n (fun i => a*f i + b*g i) p 1 (-d)
    have ef : (fun i => 1 * (a*f i + b*g i) + -d * p i) = z := by funext i; simp [z,sub_eq_add_neg]
    rw [ef,kr_linear,h] at he; linarith
  intro i hi; apply sub_eq_zero.mp
  apply kr_zero pos ((List.range n).map z) _ hz (z i) (List.mem_map_of_mem (List.mem_range.mpr hi))
  intro v hv; obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hv; exact bound j (List.mem_range.mp hj)
end E8So16InstantonComplex.BigDel
