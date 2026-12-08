import Lemmas.SplitPairRows
namespace F4Sp3Sp1InstantonComplex.C3Sparse
open ZRows
def pack (a b c : U) : ℕ := 1024*a.val + 32*b.val + c.val
lemma pack_eq {a b c x y z : U} : pack a b c = pack x y z ↔ a=x ∧ b=y ∧ c=z := by simp only [pack, Fin.ext_iff]; omega
def liftOne (i : U) (x : Pair × ℤ) : Row ℕ :=
  let (r,s) := x.1
  if i < r then [(pack i r s,x.2)] else if i = r then [] else if i < s then [(pack r i s,-x.2)] else if i = s then [] else [(pack r s i,x.2)]
set_option maxHeartbeats 1500000 in
lemma liftOne_spec (i a b c r s : U) (z : ℤ) (hab : a<b) (hbc : b<c) :
  val (liftOne i ((r,s),z)) (pack a b c) = (if a=i ∧ b=r ∧ c=s then z else 0) - (if b=i ∧ a=r ∧ c=s then z else 0) + (if c=i ∧ a=r ∧ b=s then z else 0) := by
  simp only [liftOne]; split_ifs <;> simp only [val,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,add_zero,pack_eq] <;> (try split_ifs) <;> simp only [Fin.ext_iff,Fin.lt_def] at * <;> omega
lemma valAppend {A : Type} [DecidableEq A] (l m : Row A) (a : A) : val (l++m) a = val l a + val m a := by simp [val]
lemma valCons {A : Type} [DecidableEq A] (q a : A) (z : ℤ) (l : Row A) : val ((q,z)::l) a = (if q=a then z else 0) + val l a := rfl
lemma lift_spec (i a b c : U) (hab : a<b) (hbc : b<c) (l : Row Pair) :
 val (l.flatMap (liftOne i)) (pack a b c) = (if a=i then val l (b,c) else 0) - (if b=i then val l (a,c) else 0) + (if c=i then val l (a,b) else 0) := by
 induction l with
 | nil => simp [val]
 | cons q l ih =>
   rcases q with ⟨⟨r,s⟩,z⟩
   rw [List.flatMap_cons,valAppend,liftOne_spec _ _ _ _ _ _ _ hab hbc, ih]
   simp only [valCons,Prod.mk.injEq, ite_add_zero, ← ite_and,eq_comm (a:=r),eq_comm (a:=s)]
   ring
lemma zThree_apply (p : U × Fin 24) (t : IncTuple 3) : zThree p t = (if t.1 0=p.1 then fastSplitEntry p.2 (t.1 1) (t.1 2) else 0) - (if t.1 1=p.1 then fastSplitEntry p.2 (t.1 0) (t.1 2) else 0) + (if t.1 2=p.1 then fastSplitEntry p.2 (t.1 0) (t.1 1) else 0) := by
  rw [zThree,zWedge,Fin.sum_univ_three]
  change (if _ then (-1:ℤ)^0 * _ else _) + (if _ then (-1:ℤ)^1 * _ else _) + (if _ then (-1:ℤ)^2 * _ else _) = _
  simp only [pow_zero,one_mul,pow_one,neg_one_mul,neg_one_sq]
  split_ifs <;> simp [zTwo] <;> rfl
def rows (p : U × Fin 24) := (pairs p.2).flatMap (liftOne p.1)
def tripleKey (t : IncTuple 3) := pack (t.1 0) (t.1 1) (t.1 2)
theorem rows_spec (p : U × Fin 24) (t : IncTuple 3) : zThree p t = val (rows p) (tripleKey t) := by
  have h01 := t.2 (show (0 : Fin 3)<1 by decide); have h12 := t.2 (show (1 : Fin 3)<2 by decide)
  rw [zThree_apply, rows, tripleKey, lift_spec _ _ _ _ h01 h12, pair_spec _ _ _ h12,pair_spec _ _ _ (h01.trans h12),pair_spec _ _ _ h01]
end F4Sp3Sp1InstantonComplex.C3Sparse
