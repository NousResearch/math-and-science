import Lemmas.SplitEchelon
namespace F4Sp3Sp1InstantonComplex.ZRows
abbrev Row (A : Type*) := List (A × ℤ)
def val {A : Type*} [DecidableEq A] (l : Row A) (a : A) := (l.map (fun p => if p.1 = a then p.2 else 0)).sum
def scale {A : Type*} (d : ℤ) (l : Row A) : Row A := l.map (fun p => (p.1,d * p.2))
def combine {A I : Type*} (w : I → Row A) (l : List (I × ℤ)) : Row A := l.flatMap (fun p => scale p.2 (w p.1))
def agree {A : Type*} [DecidableEq A] (u v : Row A) : Bool := (u ++ v).all (fun p => decide (val u p.1 = val v p.1))
private theorem val_absent {A : Type*} [DecidableEq A] (l : Row A) (a : A) (h : ∀ p ∈ l, p.1 ≠ a) : val l a = 0 := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    simp only [val,List.map_cons,List.sum_cons,ite_eq_right (h p (by simp)),zero_add]
    exact ih (fun q hq => h q (by simp [hq]))
theorem agree_sound {A : Type*} [DecidableEq A] {u v : Row A} (h : agree u v) (a : A) : val u a = val v a := by
  by_cases hx : ∃ p ∈ u ++ v, p.1 = a
  · obtain ⟨p,hp,rfl⟩ := hx
    exact of_decide_eq_true (List.all_eq_true.mp h p hp)
  · have hn : ∀ p ∈ u ++ v, p.1 ≠ a := fun p hp ha => hx ⟨p,hp,ha⟩
    rw [val_absent u a (fun p hp => hn p (List.mem_append_left _ hp)),val_absent v a (fun p hp => hn p (List.mem_append_right _ hp))]
private theorem val_scale {A : Type*} [DecidableEq A] (d : ℤ) (l : Row A) (a : A) : val (scale d l) a = d * val l a := by
  induction l with
  | nil => simp [val,scale]
  | cons p l ih =>
    simp only [scale,List.map_cons,val,List.sum_cons] at *
    rw [ih,mul_add]; by_cases h : p.1 = a <;> simp [h]
private theorem val_append {A : Type*} [DecidableEq A] (u v : Row A) (a : A) : val (u ++ v) a = val u a + val v a := by simp [val,List.map_append,List.sum_append]
private theorem val_combine {A I : Type*} [DecidableEq A] (w : I → Row A) (l : List (I × ℤ)) (a : A) : val (combine w l) a = (l.map (fun p => p.2 * val (w p.1) a)).sum := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    simp only [combine,List.flatMap_cons,List.map_cons,List.sum_cons,val_append,val_scale] at *
    rw [ih]
def checkCombinations {A I J : Type*} [DecidableEq A] (v : I → Row A) (w : J → Row A) (d : I → ℤ) (l : I → List (J × ℤ)) (i : I) := decide (d i ≠ 0) && agree (scale (d i) (v i)) (combine w (l i))
theorem checkCombinations_sound {A I J : Type*} [DecidableEq A] (v : I → Row A) (w : J → Row A) (d : I → ℤ) (l : I → List (J × ℤ)) (h : ∀ i, checkCombinations v w d l i = true) : Combinations (fun i => val (v i)) (fun j => val (w j)) := by
  intro i
  have hi := Bool.and_eq_true_iff.mp (h i)
  refine ⟨d i,l i,of_decide_eq_true hi.1,fun a => ?_⟩
  simpa only [val_scale,val_combine] using agree_sound hi.2 a

def checkPivot {A : Type*} [DecidableEq A] (r : Row A) (p : A) (key : A → ℕ) := decide (val r p ≠ 0) && r.all (fun q => decide (key p ≤ key q.1))
theorem check_sparse_certificate {A I : Type*} [DecidableEq A] {n : ℕ} (v : I → Row A) (w : Fin n → Row A) (p : Fin n → A) (key : A → ℕ) (d : I → ℤ) (f : I → List (Fin n × ℤ)) (e : Fin n → ℤ) (g : Fin n → List (I × ℤ)) (ord : StrictMono (key ∘ p)) (hp : ∀ i, checkPivot (w i) (p i) key = true) (hf : ∀ i, checkCombinations v w d f i = true) (hg : ∀ i, checkCombinations w v e g i = true) : Certificate (fun i => val (v i)) n := by
  refine ⟨fun i => val (w i),p,fun i => of_decide_eq_true (Bool.and_eq_true_iff.mp (hp i)).1,?_,checkCombinations_sound v w d f hf,checkCombinations_sound w v e g hg⟩
  intro i j hij
  apply val_absent
  intro q hq hqi
  have hmin : key (p j) ≤ key q.1 := of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp (hp j)).2 q hq)
  rw [hqi] at hmin
  exact (not_le_of_gt (ord hij)) hmin
end F4Sp3Sp1InstantonComplex.ZRows
