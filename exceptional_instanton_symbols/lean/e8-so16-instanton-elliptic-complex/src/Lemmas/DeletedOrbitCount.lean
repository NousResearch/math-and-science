import Lemmas.QuarticSwapRank
import Lemmas.QuarticSupport
namespace E8So16InstantonComplex
private abbrev H := ℕ × ℕ × ℕ × ℕ
private abbrev E := AddMonoid.End (H → ℕ)
private def shift (v : H) : E where
  toFun f x := f (x+v)
  map_zero' := rfl
  map_add' _ _ := rfl
private lemma cm (u v : H) : Commute (shift u) (shift v) := by ext f x; change f (x+u+v) = f (x+v+u); rw [add_right_comm]
private lemma shpow (v : H) (n : ℕ) (f : H → ℕ) (x : H) : (shift v ^ n) f x = f (x+n • v) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih => rw [pow_succ']; change (shift v ^ n) f (x+v) = _; rw [ih, succ_nsmul,add_assoc,add_comm v]
private def ev (f : H → ℕ) (x : H) : E →+ ℕ where
  toFun t := t f x
  map_zero' := rfl
  map_add' _ _ := rfl
private lemma bin (v : H) (T : E) (h : Commute (shift v) T) (n : ℕ) (f : H → ℕ) (x : H) : ((shift v+T)^n) f x = ∑ k ∈ Finset.range (n+1), n.choose k * (T^(n-k)) f (x + k • v) := by
  change ev f x ((shift v+T)^n) = _; rw [h.add_pow,map_sum]; apply Finset.sum_congr rfl; intro k _
  change (shift v ^ k) ((T^(n-k)) ((n.choose k : E) f)) x = _
  rw [AddMonoid.End.natCast_apply,map_nsmul,map_nsmul,Pi.smul_apply,Nat.nsmul_eq_mul,shpow]
private def opL (v : H) : List H → E
  | [] => shift v
  | a::r => shift a + opL v r
private lemma cmL (u v : H) (l : List H) : Commute (shift u) (opL v l) := by induction l with | nil => exact cm _ _ | cons a t ih => exact (cm u a).add_right ih
private def agg (f : H → ℕ) (v : H) : List H → ℕ → H → ℕ
  | [], n, x => f (x + n • v)
  | a::r, n, x => ∑ k ∈ Finset.range (n+1), n.choose k * agg f v r (n-k) (x+k • a)
private lemma agg_ok (f : H → ℕ) (v : H) (l : List H) (n : ℕ) (x : H) : ((opL v l)^n) f x = agg f v l n x := by
  induction l generalizing n x with
  | nil => exact shpow _ _ _ _
  | cons a l ih => rw [opL,bin _ _ (cmL _ _ _)]; simp only [agg,ih]
private def dvec (a : Fin 5) : H := (if a.val=0 ∨ a.val=4 then 1 else 0, a.val%2, if a.val<2 then 1 else 0,10^a.val)
private def htag (x : H) : QuarticTag := ⟨x.1,x.2.1,decide (x.2.2.1%2=1)⟩
private lemma steptag (x : H) (a : Fin 5) : quarticStep (htag x) a = htag (x + dvec a) := by
  rcases x with ⟨u,v,c,h⟩
  have e : (c+1)%2=1 ↔ ¬c%2=1 := by omega
  fin_cases a <;> simp [htag,dvec,quarticStep,Prod.mk_add_mk,e] <;> by_cases he : c%2=0 <;> simp [he,show c%2=1 ↔ ¬ c%2=0 by omega]
private def hist {n} (w : Fin n → Fin 5) : H := ∑ i, dvec (w i)
private lemma ht (n : ℕ) (w : Fin n → Fin 5) (x : H) : quarticTag n (htag x) w = htag (x+hist w) := by
  induction n generalizing x with
  | zero => simp [quarticTag,hist]
  | succ n ih => rw [quarticTag,steptag,ih]; simp only [hist,Fin.sum_univ_succ,add_assoc]
private def digs := [dvec 0,dvec 1,dvec 2,dvec 3]
private abbrev op := opL (dvec 4) digs
private lemma op_apply (f : H → ℕ) (x : H) : op f x = f (x+dvec 0) + f (x+dvec 1) + f (x+dvec 2) + f (x+dvec 3) + f (x+dvec 4) := by
  change f (x+dvec 0) + (f (x+dvec 1) + (f (x+dvec 2) + (f (x+dvec 3) + f (x+dvec 4)))) = _; ac_rfl
private lemma eval_sum (n : ℕ) (f : H → ℕ) (x : H) : ∑ w : Fin n → Fin 5, f (x + hist w) = (op^n) f x := by
  induction n generalizing x with
  | zero => simp [hist]
  | succ n ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Fin 5)).sum_comp,Fintype.sum_prod_type,Fin.sum_univ_five,pow_succ']
    have he (a : Fin 5) (v : Fin n → Fin 5) : hist (Fin.cons a v) = dvec a + hist v := by simp [hist, Fin.sum_univ_succ]
    change _ = op ((op^n) f) x; rw [op_apply]; simp [Fin.consEquiv,he,← add_assoc,ih]
def quarticLoss (x : ℕ) : ℕ := if [242,422,602,1151,1331,1511,2060,2240,2420,2600].contains x then 1 else if x == 161 then 6 else if [341,521,701,1070,1250,1430,1610].contains x then 7 else if x == 80 then 27 else if x == 260 then 34 else if [440,620,800].contains x then 35 else 0
private def valDel (x : H) := quarticOrbitValue (htag x) - quarticLoss x.2.2.2
def deletedPredict (w : Weight 4) := quarticPredict w - quarticLoss (hist w).2.2.2
private lemma qhist (w : Weight 4) : quarticPredict w = quarticOrbitValue (htag (hist w)) := by
  change quarticOrbitValue (quarticTag 8 (htag 0) w) = _; rw [ht,zero_add]
lemma predict_perm (w : Weight 4) (p : Equiv.Perm (Fin 8)) : quarticPredict (w ∘ p) = quarticPredict w := by simp only [qhist,hist,Equiv.sum_comp p (fun i => dvec (w i)),Function.comp_apply]
lemma deletedPredict_perm (w : Weight 4) (p : Equiv.Perm (Fin 8)) : deletedPredict (w ∘ p) = deletedPredict w := by simp only [deletedPredict,predict_perm,hist,Function.comp_apply,Equiv.sum_comp p (fun i => dvec (w i))]
private lemma valCheck : agg valDel (dvec 4) digs 8 0 = 936844 := by decide +kernel
theorem deletedPredict_total : ∑ w : Weight 4, deletedPredict w = 936844 := by
  simpa only [zero_add,valDel,deletedPredict,qhist] using (eval_sum 8 valDel 0).trans ((agg_ok valDel (dvec 4) digs 8 0).trans valCheck)
end E8So16InstantonComplex
