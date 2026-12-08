import Lemmas.SplitFourElimOps
namespace F4Sp3Sp1InstantonComplex.FourElim
open ZRows
variable {A : Type*} [DecidableEq A]
private theorem val_cons (b : A × ℤ) (l : Row A) (a : A) : val (b::l) a = (if b.1=a then b.2 else 0)+val l a := rfl
private def addEntry (p : A × ℤ) : Row A → Row A
  | [] => if p.2 = 0 then [] else [p]
  | q::l => if p.1 = q.1 then (if p.2+q.2 = 0 then l else (p.1,p.2+q.2)::l) else q :: addEntry p l
private theorem val_addEntry (p : A × ℤ) (l : Row A) (a : A) : val (addEntry p l) a = (if p.1=a then p.2 else 0)+val l a := by
  induction l with
  | nil => simp only [addEntry]; split <;> simp_all [val]
  | cons q l ih => simp only [addEntry]; split <;> rename_i h
                   · split <;> split_ifs <;> simp_all [val_cons] <;> omega
                   · rw [val_cons,ih,val_cons]; omega
private def addScaled (d : ℤ) (r s : Row A) : Row A := r.foldr (fun p l => addEntry (p.1,d*p.2) l) s
private theorem val_addScaled (d : ℤ) (r s : Row A) (a : A) : val (addScaled d r s) a = d*val r a + val s a := by
  induction r with
  | nil => simp [addScaled,val]
  | cons p l ih => change val (addEntry (p.1,d*p.2) (addScaled d l s)) a = _; rw [val_addEntry,ih,val_cons]; by_cases h : p.1=a <;> simp [h,mul_add,add_assoc]
private def pivot? (u : Row A) : Option (A × ℤ) := u.find? (fun p => decide (val u p.1 ≠ 0))
private theorem pivot_none (u : Row A) (h : pivot? u = none) : val u = fun _ => 0 := by
  have hz : ∀ p ∈ u, val u p.1 = 0 := by simpa [pivot?,List.find?_eq_none] using h
  funext a; by_cases ha : ∃ p ∈ u, p.1 = a
  · obtain ⟨p,hp,rfl⟩ := ha; exact hz p hp
  · apply List.sum_eq_zero; intro z hz'; obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hz'; simp [show p.1 ≠ a from fun h => ha ⟨p,hp,h⟩]
private def residual (p : A) (u r : Row A) : Row A := if val r p = 0 then r else addScaled (-(val r p)) u (scale (val u p) r)
private def normScale (p : A) (u r : Row A) : ℤ := if val r p = 0 then val u p else 1
private theorem val_res (p : A) (u r : Row A) (a : A) : normScale p u r * val (residual p u r) a = val u p * val r a - val r p * val u a := by
  have hs (d : ℤ) : val (scale d r) a = d * val r a := by
    induction r with
    | nil => simp [scale,val]
    | cons x l ih => change val ((x.1,d*x.2)::scale d l) a = _; rw [val_cons,ih,val_cons]; by_cases h : x.1=a <;> simp [h,mul_add]
  unfold residual normScale; split <;> rename_i h
  · simp [h]
  · simp [val_addScaled,hs]; ring
def run {A : Type*} [DecidableEq A] : ℕ → List (Row A) → ℕ
  | 0, _ => 0
  | _+1, [] => 0
  | k+1, u::rs => match pivot? u with
    | none => run k rs
    | some p => run k (rs.map (residual p.1 u)) + 1
abbrev family (rs : List (Row A)) (i : {r // r ∈ rs}) : A → ℤ := val i.val
omit [DecidableEq A] in
theorem transfer {I J : Type*} {v : I → A → ℤ} {w : J → A → ℤ} {n} (hv : Combinations v w) (hw : Combinations w v) (H : Certificate w n) : Certificate v n := by
  obtain ⟨b,p,hd,ht,h₁,h₂⟩ := H
  exact ⟨b,p,hd,ht,fun i => trans (hv i) h₁,fun j => trans (h₂ j) hw⟩
private theorem emptyCert : Certificate (family ([] : List (Row A))) 0 := by
  exact ⟨Fin.elim0,Fin.elim0,fun i => i.elim0,fun i => i.elim0,fun i => (List.not_mem_nil i.2).elim,fun i => i.elim0⟩
private theorem mapCert {rs : List (Row A)} (f : Row A → Row A) {n : ℕ} (H : Certificate (family (rs.map f)) n) : Certificate (fun i : {r // r ∈ rs} => val (f i.val)) n := by
  apply transfer (w:=family (rs.map f)) _ _ H
  · intro i; exact generator (family (rs.map f)) ⟨f i.val,List.mem_map_of_mem i.2⟩
  · rintro ⟨r,hr⟩; obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
    exact generator (fun i : {r // r ∈ rs} => val (f i.val)) ⟨s,hs⟩
/-- Sparse integer elimination is a two-sided certificate, including dependent and repeated rows. -/
theorem run_sound (rs : List (Row A)) (k : ℕ) (hk : k = rs.length) : Certificate (family rs) (run k rs) := by
  induction k generalizing rs with
  | zero => have h : rs=[] := List.length_eq_zero_iff.mp hk.symm; subst rs; exact emptyCert
  | succ k ih =>
    cases rs with
    | nil => simp at hk
    | cons u rs =>
      have hlen : k = rs.length := by simpa using hk
      rw [run]; split <;> rename_i hp
      · have hz := pivot_none u hp
        apply transfer (w:=family rs) _ _ (ih _ hlen)
        · rintro ⟨r,hr⟩; rcases List.mem_cons.mp hr with e|hs
          · subst r; change Mem (family rs) (val u); rw [hz]; exact mzero _
          · exact generator (family rs) ⟨r,hs⟩
        · intro i; exact generator (family (u::rs)) ⟨i.val,List.mem_cons_of_mem u i.2⟩
      · rename_i p
        have hn : val u p.1 ≠ 0 := of_decide_eq_true (List.find?_some (p:=fun q : A × ℤ => decide (val u q.1 ≠ 0)) hp)
        let j : {r // r ∈ rs} → {r // r ∈ u::rs} := fun i => ⟨i.val,List.mem_cons_of_mem u i.2⟩
        refine pivot_step (j:=j) (u:=val u) (p:=p.1) (generator (family (u::rs)) ⟨u,by simp⟩) hn ?_ (d:=fun b => normScale p.1 u b.val) ?_ (r:=fun b => val (residual p.1 u b.val)) (fun b t => val_res _ _ _ _) (mapCert _ (ih _ (by simpa using hlen)))
        · rintro ⟨r,hr⟩; rcases List.mem_cons.mp hr with rfl|hs
          · exact Or.inl rfl
          · exact Or.inr ⟨⟨r,hs⟩,rfl⟩
        · intro b; unfold normScale; split <;> simp_all
end F4Sp3Sp1InstantonComplex.FourElim
