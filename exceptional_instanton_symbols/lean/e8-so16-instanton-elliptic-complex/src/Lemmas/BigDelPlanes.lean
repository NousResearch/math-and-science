import Lemmas.QuarticSparseTrim
namespace E8So16InstantonComplex.BigDel
abbrev Planes := List (ℤ × ℕ)
def pv (x : Planes) (i : ℕ) : ℤ := match x with | [] => 0 | (a,m)::xs => (if m.testBit i then a else 0) + pv xs i
def diff (x y : ℕ) := x ^^^ (x &&& y)
lemma diff_bit (x y i) : (diff x y).testBit i = (x.testBit i && !y.testBit i) := by simp only [diff,Nat.testBit_xor,Nat.testBit_and]; cases x.testBit i <;> cases y.testBit i <;> rfl
def join (a : ℤ) (m : ℕ) (xs : Planes) : Planes := if a=0 ∨ m=0 then xs else match xs with | [] => [(a,m)] | (b,t)::ys => if a=b ∧ m &&& t = 0 then (b,m ||| t)::ys else (b,t)::join a m ys
lemma join_val (a m xs i) : pv (join a m xs) i = (if m.testBit i then a else 0) + pv xs i := by
  induction xs with
  | nil => by_cases h : a=0 ∨ m=0
           · rcases h with rfl|rfl <;> simp [join,pv]
           · simp [join,h,pv]
  | cons p ys ih =>
    obtain ⟨b,t⟩ := p; by_cases h : a=0 ∨ m=0
    · rcases h with rfl|rfl <;> simp [join]
    · rw [join,ite_eq_right h]
      by_cases hh : a=b ∧ m &&& t = 0
      · obtain ⟨rfl,he⟩ := hh; have hz := congrArg (fun w : ℕ => w.testBit i) he
        simp only [Nat.testBit_and,Nat.zero_testBit] at hz
        simp only [he,and_self,↓reduceIte,pv,Nat.testBit_or]; cases hm : m.testBit i <;> cases ht : t.testBit i <;> simp_all
      · simp only [hh,↓reduceIte,pv,ih]; omega

def insert (a : ℤ) (m : ℕ) (xs : Planes) : Planes := if a=0 ∨ m=0 then xs else match xs with | [] => [(a,m)] | (b,t)::ys => join b (diff t m) (join (a+b) (m &&& t) (insert a (diff m t) ys))
lemma insert_val (a m xs i) : pv (insert a m xs) i = (if m.testBit i then a else 0) + pv xs i := by
  induction xs generalizing m with
  | nil => by_cases h : a=0 ∨ m=0
           · rcases h with rfl|rfl <;> simp [insert,pv]
           · simp [insert,h,pv]
  | cons p ys ih =>
    obtain ⟨b,t⟩ := p; by_cases h : a=0 ∨ m=0
    · rcases h with rfl|rfl <;> simp [insert]
    · rw [insert,ite_eq_right h]; simp only [join_val,ih,diff_bit,Nat.testBit_and,pv]; cases m.testBit i <;> cases t.testBit i <;> simp [add_assoc]

def mulP (a : ℤ) (xs : Planes) := xs.map fun (b,t) => (a*b,t)
def plusP (a : ℤ) (xs ys : Planes) : Planes := match xs with | [] => ys | (b,t)::zs => plusP a zs (insert (a*b) t ys)
lemma mulP_val (a xs i) : pv (mulP a xs) i = a * pv xs i := by induction xs with | nil => simp [mulP,pv] | cons p l ih => obtain ⟨b,t⟩ := p; change (if t.testBit i then a*b else 0) + pv (mulP a l) i = a * ((if t.testBit i then b else 0) + pv l i); rw [ih,mul_add]; split <;> simp
lemma plusP_val (a xs ys i) : pv (plusP a xs ys) i = a*pv xs i + pv ys i := by induction xs generalizing ys with | nil => simp [plusP,pv] | cons p l ih => obtain ⟨b,t⟩ := p; simp only [plusP,ih,insert_val,pv,mul_add]; cases t.testBit i <;> simp <;> ring

def axpy (a b : ℤ) (x y : Planes) := plusP a x (mulP b y)
theorem axpy_val (a b : ℤ) (x y : Planes) (i : ℕ) : pv (axpy a b x y) i = a * pv x i + b * pv y i := by rw [axpy,plusP_val,mulP_val]
end E8So16InstantonComplex.BigDel
