import Lemmas.CubicMinorData
namespace E6InstantonComplex.RCSparse
abbrev Row (K : Type) := List (K × ℤ)
def coeff {K : Type} [DecidableEq K] (r : Row K) (j : K) : ℤ := (r.map (fun p => if p.1 = j then p.2 else 0)).sum
@[simp] theorem coeff_nil {K : Type} [DecidableEq K] (j : K) : coeff [] j = 0 := rfl
@[simp] theorem coeff_cons {K : Type} [DecidableEq K] (p : K × ℤ) (r : Row K) (j : K) : coeff (p::r) j = (if p.1 = j then p.2 else 0) + coeff r j := by simp [coeff]
@[simp] theorem coeff_append {K : Type} [DecidableEq K] (r s : Row K) (j : K) : coeff (r++s) j = coeff r j + coeff s j := by simp [coeff]
def scaleRow {K : Type} (a : ℤ) (r : Row K) : Row K := r.map fun p => (p.1,a*p.2)
@[simp] theorem coeff_scale {K : Type} [DecidableEq K] (a : ℤ) (r : Row K) (j : K) : coeff (scaleRow a r) j = a * coeff r j := by
  induction r with
  | nil => simp [scaleRow]
  | cons p r ih => simp only [scaleRow,List.map_cons,coeff_cons] at *; rw [ih,mul_add]; split_ifs <;> simp
def bindRow {K L : Type} (w : Row K) (rows : K → Row L) : Row L := w.flatMap fun p => scaleRow p.2 (rows p.1)
theorem coeff_bind {K L : Type} [DecidableEq K] [DecidableEq L] [Fintype K] (w : Row K) (rows : K → Row L) (j : L) : coeff (bindRow w rows) j = ∑ k, coeff w k * coeff (rows k) j := by
  induction w with
  | nil => simp [bindRow]
  | cons p w ih =>
    rw [show bindRow (p::w) rows = scaleRow p.2 (rows p.1) ++ bindRow w rows by rfl,coeff_append,coeff_scale,ih]
    simp only [coeff_cons,add_mul,Finset.sum_add_distrib,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
private theorem coeff_outside {K : Type} [DecidableEq K] (r : Row K) (j : K) (h : ∀ p ∈ r, p.1 ≠ j) : coeff r j = 0 := by
  induction r with
  | nil => rfl
  | cons p r ih => simp [h p (by simp), ih (fun q hq => h q (by simp [hq]))]
def unitCheck {K : Type} [DecidableEq K] (i : K) (r : Row K) : Bool := (coeff r i % 3 == 1) && r.all (fun p => p.1 == i || coeff r p.1 % 3 == 0)
theorem unitCheck_sound {K : Type} [DecidableEq K] (i : K) (r : Row K) (h : unitCheck i r = true) (j : K) : (coeff r j : ZMod 3) = if i=j then 1 else 0 := by
  simp only [unitCheck,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,Bool.or_eq_true] at h
  by_cases e : i=j
  · subst j; rw [ite_eq_left rfl]; exact (ZMod.intCast_eq_intCast_iff' _ 1 3).mpr h.1
  · rw [ite_eq_right e]
    by_cases hj : ∃ p ∈ r, p.1=j
    · obtain ⟨p,hp,rfl⟩ := hj
      exact (ZMod.intCast_eq_intCast_iff' _ 0 3).mpr ((h.2 p hp).resolve_left (Ne.symm e))
    · rw [coeff_outside r j (fun p hp e => hj ⟨p,hp,e⟩),Int.cast_zero]
def tab {K : Type} (keys : List K) (f : K → ℤ) : Row K := keys.filterMap fun k => if f k = 0 then none else some (k,f k)
lemma coeff_tab {K : Type} [DecidableEq K] (keys : List K) (f : K → ℤ) (j : K) (hn : keys.Nodup) : coeff (tab keys f) j = if j ∈ keys then f j else 0 := by
  induction keys with
  | nil => simp [tab]
  | cons k ks ih =>
    obtain ⟨hks,hn⟩ := List.nodup_cons.mp hn
    unfold tab at *; rw [List.filterMap_cons]; by_cases hz : f k = 0 <;> by_cases he : k=j
    · subst j; simp [hz,ih hn,hks]
    · simp [hz,ih hn, Ne.symm he]
    · subst j; simp [hz,ih hn,hks]
    · simp [hz,he,ih hn, Ne.symm he]
def labels : List RCLabel := (List.finRange 52).map Sum.inl ++ (List.finRange 26).map Sum.inr
lemma labels_nodup : labels.Nodup := by decide +kernel
lemma labels_mem (j : RCLabel) : j ∈ labels := by cases j <;> simp [labels]
def pairRow (a b : Fin 54) : Row RCLabel := tab labels fun j => rcInt2 j a b
lemma coeff_pair (a b : Fin 54) (j : RCLabel) : coeff (pairRow a b) j = rcInt2 j a b := by rw [pairRow,coeff_tab _ _ _ labels_nodup,ite_eq_left (labels_mem _)]
def withAxis (a : Fin 54) (r : Row RCLabel) : Row RCColumn := r.map fun p => ((p.1,a),p.2)
lemma coeff_axis (a : Fin 54) (r : Row RCLabel) (j : RCColumn) : coeff (withAxis a r) j = if a=j.2 then coeff r j.1 else 0 := by
  obtain ⟨j,b⟩ := j
  induction r with
  | nil => simp [withAxis]
  | cons p r ih => simp only [withAxis,List.map_cons,coeff_cons,Prod.mk.injEq] at *; rw [ih]; split_ifs <;> simp_all
abbrev PairTable := Fin 54 → Fin 54 → Row RCLabel
def triple (P : PairTable) (t : IncTuple 3) : Row RCColumn := withAxis (t.1 0) (P (t.1 1) (t.1 2)) ++ scaleRow (-1) (withAxis (t.1 1) (P (t.1 0) (t.1 2))) ++ withAxis (t.1 2) (P (t.1 0) (t.1 1))
lemma coeff_triple (P : PairTable) (hP : ∀ a b j, coeff (P a b) j = rcInt2 j a b) (t : IncTuple 3) (j : RCColumn) : coeff (triple P t) j = rcInt3 j t := by simp [triple, coeff_axis,hP,rcInt3,sub_eq_add_neg,add_assoc,neg_ite]
set_option maxRecDepth 8000 in
theorem sound (row : RCColumn → IncTuple 3) (W : RCColumn → Row RCColumn) (P : PairTable) (hP : ∀ a b j, coeff (P a b) j = rcInt2 j a b) (h : ∀ i, unitCheck i (bindRow (W i) (fun k => triple P (row k))) = true) : CubicMinorData := by
  refine ⟨row,(Matrix.of fun i k => (coeff (W i) k : ZMod 3)),?_⟩
  ext i j
  have he := unitCheck_sound i _ (h i) j
  rw [coeff_bind] at he
  simp only [Int.cast_sum,Int.cast_mul,coeff_triple P hP] at he
  change (∑ k : RCColumn, (coeff (W i) k : ZMod 3) * (rcInt3 j (row k) : ZMod 3)) = _
  rw [Matrix.one_apply]; exact he
end E6InstantonComplex.RCSparse
