import Lemmas.QuarticSparseKeys
namespace E8So16InstantonComplex.QuarticSparse
open Sparse
def atom (d : Bool) (a b : Ax) (g : Gen) (s : Slot) (j : Ax) : Option (Fin Size × ℤ) :=
  let k := s.put (a,b,mate g j,j)
  if good d k ∧ coef g j ≠ 0 then some (ix k,s.sign*coef g j) else none
def slotRow (d : Bool) (a b : Ax) (g : Gen) (s : Slot) : Row Size := (List.finRange 128).filterMap (atom d a b g s)
def term (a b : Ax) (g : Gen) (s : Slot) (k : Key) : ℤ :=
  let p := s.pull k
  if p.1 = a ∧ p.2.1 = b then s.sign * quarticRelZ g p.2.2.1 p.2.2.2 else 0
private def obs (x : Fin Size) (v : Option (Fin Size × ℤ)) : ℤ := match v with | none => 0 | some (i,e) => if x=i then e else 0
private lemma sum_filter (l : List Ax) (f : Ax → Option (Fin Size × ℤ)) (x) : val (l.filterMap f) x = (l.map (fun j => obs x (f j))).sum := by
  induction l with
  | nil => rfl
  | cons j l ih => cases h : f j with
                   | none => simp [h,ih,obs]
                   | some p => obtain ⟨i,e⟩ := p; simp [h,val,ih,obs]
private lemma atAtom (d a b g s k j) : obs (ix k) (atom d a b g s j) = if j=(s.pull k).2.2.2 then (if good d k then term a b g s k else 0) else 0 := by
  unfold atom; dsimp only
  by_cases hp : k = s.put (a,b,mate g j,j)
  · subst k
    have hl : s.pull (s.put (a,b,mate g j,j)) = (a,b,mate g j,j) := (s.eq_put _ _).mp rfl
    simp only [term,hl,coefficient,↓reduceIte,and_self]
    by_cases h : good d (s.put (a,b,mate g j,j)) <;> by_cases hc : coef g j = 0 <;> simp [h,hc,obs]
  · have hn : ix k ≠ ix (s.put (a,b,mate g j,j)) := fun h => hp (ix_inj h)
    have hp' := mt (s.eq_put _ _).mpr hp
    by_cases hj : j = (s.pull k).2.2.2
    · subst j; unfold term; dsimp only
      by_cases hw : (s.pull k).1 = a ∧ (s.pull k).2.1 = b
      · have hm : (s.pull k).2.2.1 ≠ mate g (s.pull k).2.2.2 := by intro h; exact hp' (Prod.ext hw.1 (Prod.ext hw.2 (Prod.ext h rfl)))
        simp [coefficient,hm,hw]; split <;> simp only [obs,ite_eq_right_iff.mpr (fun h => (hn h).elim)]
      · simp [hw]; split <;> simp only [obs,ite_eq_right_iff.mpr (fun h => (hn h).elim)]
    · simp [hj]; split <;> simp only [obs,ite_eq_right_iff.mpr (fun h => (hn h).elim)]
lemma val_slot (d a b g s k) : val (slotRow d a b g s) (ix k) = if good d k then term a b g s k else 0 := by
  unfold slotRow; rw [sum_filter]; simp only [atAtom]; change ((List.ofFn id).map _).sum = _
  rw [List.map_ofFn,List.sum_ofFn]; simp
private def slots : List Slot := [.ab,.ac,.ad,.bc,.bd,.cd]
def sparseCol (d : Bool) (c : QuarticColumn) : Row Size := ((slots.flatMap (slotRow d c.1.1.1 c.1.1.2 c.2)).mergeSort fun x y => x.1 ≤ y.1)
private lemma val_sum (l : Row Size) (i) : val l i = (l.map fun z => if i=z.1 then z.2 else 0).sum := by induction l with | nil => rfl | cons p l ih => cases p; simp [val,ih]
private lemma val_append (l m : Row Size) (i) : val (l++m) i = val l i + val m i := by simp [val_sum]
lemma val_raw (d c k) : val (sparseCol d c) (ix k) = if good d k then (slots.map fun s => term c.1.1.1 c.1.1.2 c.2 s k).sum else 0 := by
  unfold sparseCol
  rw [val_sum]; rw [(List.Perm.map _ (List.mergeSort_perm _ _)).sum_eq,← val_sum]
  by_cases h : good d k <;> simp [slots,val_append,val_slot,h]
def tupleKey (t : IncTuple 4) : Key := (t.1 0,t.1 1,t.1 2,t.1 3)
private lemma pairval {a b x y : Ax} (hab : a<b) (hxy : x<y) : pairAltZ a b x y = if x=a ∧ y=b then 1 else 0 := by
  have hn : ¬(y=a ∧ x=b) := by rintro ⟨rfl,rfl⟩; exact lt_asymm hab hxy
  unfold pairAltZ axisDeltaZ
  by_cases h : x=a <;> by_cases k : y=b <;> by_cases m : y=a <;> by_cases n : x=b <;> simp_all
private lemma factor {x y a b : Ax} (hab : a<b) (hxy : x<y) (q : ℤ) : pairAltZ a b x y * q = if x=a ∧ y=b then q else 0 := by rw [pairval hab hxy]; split <;> simp
lemma val_tuple (d c t) : val (sparseCol d c) (ix (tupleKey t)) = if good d (tupleKey t) then quarticEntryZ t c.1.1.1 c.1.1.2 c.2 else 0 := by
  rw [val_raw]; congr 1
  have h (i j : Fin 4) (hij : i<j) := t.2 hij
  simp only [slots,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,term,Slot.pull,Slot.sign,tupleKey,quarticEntryZ]
  simp only [factor c.1.2 (h 0 1 (by decide)),factor c.1.2 (h 0 2 (by decide)),factor c.1.2 (h 0 3 (by decide)),factor c.1.2 (h 1 2 (by decide)),factor c.1.2 (h 1 3 (by decide)),factor c.1.2 (h 2 3 (by decide)),one_mul,neg_one_mul,add_zero,sub_eq_add_neg,neg_ite,neg_zero]
  ring
end E8So16InstantonComplex.QuarticSparse
