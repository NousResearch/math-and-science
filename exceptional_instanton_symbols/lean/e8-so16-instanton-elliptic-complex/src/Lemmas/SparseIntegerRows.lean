import Lemmas.SparseRank
namespace E8So16InstantonComplex.Sparse
abbrev Row (n : ℕ) := List (Fin n × ℤ)
def val {n : ℕ} (x : Row n) (k : Fin n) : ℤ := match x with
 | [] => 0
 | (i,a)::t => (if k=i then a else 0) + val t k
def scale {n} (a : ℤ) (x : Row n) : Row n := x.map fun p => (p.1,a*p.2)
theorem val_scale {n} (a : ℤ) (x : Row n) (k) : val (scale a x) k = a*val x k := by
 induction x with
 | nil => simp [scale,val]
 | cons p l ih => obtain ⟨i,b⟩ := p; change (if k=i then a*b else 0) + val (scale a l) k = a * ((if k=i then b else 0) + val l k); rw [ih,mul_add]; split <;> simp
def mergeHead {n} (b : ℤ) (i : Fin n) (c : ℤ) (next : Row n → Row n) : Row n → Row n
 | [] => (i,c)::next []
 | (j,d)::ys => if i < j then (i,c)::next ((j,d)::ys) else if j < i then (j,b*d)::mergeHead b i c next ys else
        let t := next ys
        if c+b*d=0 then t else (i,c+b*d)::t
def blend {n} (a b : ℤ) : Row n → Row n → Row n
 | [], y => scale b y
 | (i,c)::xs, y => mergeHead b i (a*c) (blend a b xs) y
example : blend (n:=3) 2 (-1) [(0,1),(2,3)] [(1,3),(2,6)] = [(0,2),(1,-3)] := by decide +kernel
theorem val_blend {n} (a b : ℤ) (x y : Row n) (k) : val (blend a b x y) k = a*val x k + b*val y k := by
 induction x generalizing y with
 | nil => simp [blend,val,val_scale]
 | cons p xs ih =>
   obtain ⟨i,c⟩ := p
   rw [blend.eq_2]
   induction y with
   | nil => simp only [mergeHead,val,ih]; split <;> simp [mul_add]
   | cons p ys ihr =>
     obtain ⟨j,d⟩ := p
     rw [mergeHead.eq_2]; split
     · simp only [val,ih]; split_ifs <;> ring
     · rename_i h; split
       · simp only [val,ihr]; split_ifs <;> ring
       · rename_i h'; have : j=i := le_antisymm (le_of_not_gt h) (le_of_not_gt h'); subst j
         dsimp only; split <;> rename_i hh
         · rw [ih]; simp only [val]; split_ifs <;> linarith
         · simp only [val,ih]; split_ifs <;> ring
end E8So16InstantonComplex.Sparse
