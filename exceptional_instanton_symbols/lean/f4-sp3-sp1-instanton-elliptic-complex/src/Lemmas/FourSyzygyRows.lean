import Lemmas.SplitRankReplay
namespace F4Sp3Sp1InstantonComplex.FourSyz
open C3Sparse ZRows
abbrev R := Row ℕ
def key4 (a b c d : U) : ℕ := 32768*a.val+1024*b.val+32*c.val+d.val
lemma key4_iff {a b c d x y z w : U} : key4 a b c d = key4 x y z w ↔ a=x ∧ b=y ∧ c=z ∧ d=w := by simp only [key4,Fin.ext_iff]; omega
def ins (i a b c : U) (v : ℤ) : R := if i<a then [(key4 i a b c,v)] else if i=a then [] else if i<b then [(key4 a i b c,-v)] else if i=b then [] else if i<c then [(key4 a b i c,v)] else if i=c then [] else [(key4 a b c i,-v)]
set_option maxHeartbeats 3000000 in
lemma ins_spec (i a b c w x y z : U) (v : ℤ) (h₁ : w<x) (h₂ : x<y) (h₃ : y<z) : val (ins i a b c v) (key4 w x y z) = (if w=i ∧ x=a ∧ y=b ∧ z=c then v else 0) - (if x=i ∧ w=a ∧ y=b ∧ z=c then v else 0) + (if y=i ∧ w=a ∧ x=b ∧ z=c then v else 0) - (if z=i ∧ w=a ∧ x=b ∧ y=c then v else 0) := by
  simp only [ins]; split_ifs <;> simp only [val,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,add_zero,key4_iff] <;> (try split_ifs) <;> simp only [Fin.ext_iff,Fin.lt_def] at * <;> omega
def lift (i : U) (q : ℕ × ℤ) := ins i (Fin.ofNat 28 (q.1/1024)) (Fin.ofNat 28 (q.1/32%32)) (Fin.ofNat 28 (q.1%32)) q.2
def valid (n : ℕ) := n/1024<28 ∧ n/32%32<28 ∧ n%32<28
private lemma pvalid (p : U × Fin 24) : ∀ q ∈ rows p, valid q.1 := by
 intro q h; obtain ⟨e,he,hq⟩ := List.mem_flatMap.mp h; rcases e with ⟨⟨a,b⟩,v⟩
 unfold liftOne at hq; dsimp only at hq
 split_ifs at hq <;> simp only [List.mem_singleton,List.not_mem_nil] at hq
 all_goals subst q; simp only [valid,pack]; have := a.isLt; have := b.isLt; have := p.1.isLt; omega
private lemma lift_spec (i w x y z : U) (h₁ : w<x) (h₂ : x<y) (h₃ : y<z) (l : R) (h : ∀ q ∈ l,valid q.1) : val (l.flatMap (lift i)) (key4 w x y z) = (if w=i then val l (pack x y z) else 0) - (if x=i then val l (pack w y z) else 0) + (if y=i then val l (pack w x z) else 0) - (if z=i then val l (pack w x y) else 0) := by
 induction l with
 | nil => simp [val]
 | cons q l ih =>
   rcases q with ⟨n,v⟩; obtain ⟨ha,hb,hc⟩ := h (n,v) (by simp)
   have he (a b c : U) : a = Fin.ofNat 28 (n/1024) ∧ b = Fin.ofNat 28 (n/32%32) ∧ c = Fin.ofNat 28 (n%32) ↔ n = pack a b c := by simp only [Fin.ext_iff,Fin.val_ofNat,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb,Nat.mod_eq_of_lt hc,pack]; have := a.isLt; have := b.isLt; have := c.isLt; omega
   rw [List.flatMap_cons,valAppend,lift,ins_spec _ _ _ _ _ _ _ _ _ h₁ h₂ h₃,ih (fun q hq => h q (by simp [hq]))]
   simp only [he,valCons,ite_add_zero,←ite_and]; ring

def row4 (i j : U) (g : Fin 24) : R := (rows (j,g)).flatMap (lift i)
theorem rows_spec (i j : U) (g : Fin 24) (t : IncTuple 4) : val (row4 i j g) (key4 (t.val 0) (t.val 1) (t.val 2) (t.val 3)) = zFour (i,j,g) t := by
 rw [row4,lift_spec _ _ _ _ _ (t.property (by decide : (0:Fin 4)<1)) (t.property (by decide : (1:Fin 4)<2)) (t.property (by decide : (2:Fin 4)<3)) _ (pvalid _)]
 unfold zFour zWedge; rw [Fin.sum_univ_four]; simp only [C3Sparse.rows_spec]; change _ = (if _ then (-1:ℤ)^0*_ else _) + (if _ then (-1:ℤ)^1*_ else _) + (if _ then (-1:ℤ)^2*_ else _) + (if _ then (-1:ℤ)^3*_ else _); simp only [pow_zero,one_mul,pow_one,neg_one_mul,neg_one_sq,show (-1:ℤ)^3= -1 by decide,sub_eq_add_neg,apply_ite Neg.neg,neg_zero]; rfl
end F4Sp3Sp1InstantonComplex.FourSyz
