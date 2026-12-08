import Lemmas.QuartWeightsData
namespace E8E7Sp1InstantonComplex.QuartWeights
open QuartSym Replay
lemma zip_perm {a b : List D} (hp : a.Perm b) (c : List D) (hc : c.length=a.length) : ∃ e, c.Perm e ∧ (a.zipWith (· + ·) c).Perm (b.zipWith (· + ·) e) := by
  induction hp generalizing c with
  | nil => exact ⟨c,.refl _,.refl _⟩
  | cons x h ih =>
    cases c with
    | nil => simp at hc
    | cons y ys => obtain ⟨e,he,hs⟩ := ih ys (by simpa using hc); exact ⟨y::e,he.cons _,hs.cons _⟩
  | swap x y v =>
    cases c with
    | nil => simp at hc
    | cons a as => cases as with
                   | nil => simp at hc
                   | cons b bs => exact ⟨b::a::bs,List.Perm.swap _ _ _, List.Perm.swap _ _ _⟩
  | trans p q ih iq => obtain ⟨e,he,hs⟩ := ih c hc; obtain ⟨f,hf,ht⟩ := iq e (he.length_eq.symm.trans (hc.trans p.length_eq)); exact ⟨f,he.trans hf,hs.trans ht⟩
def lc (v : List D) := Nat.ofDigits 32 (v.map Fin.val)
lemma key_lc (v : List D) (h : v.length=9) : key v = lc v := by
  have hl : List.ofFn (prof v) = v := by
    apply List.ext_getElem (by simp [h]); intro i hi hj
    simp only [List.getElem_ofFn,prof,List.getElem?_eq_getElem hj,Option.getD_some]
  change Nat.ofDigits 32 (List.ofFn (Fin.val ∘ prof v)) = _
  rw [←List.map_ofFn,hl]; rfl
lemma lc_add (a b : List D) (h : a.length=b.length) (ha : ∀ x ∈ a, x.val≤12) (hb : ∀ x ∈ b, x.val≤12) : lc (a.zipWith (·+·) b) = lc a+lc b := by
  induction a generalizing b with
  | nil => cases b <;> simp_all [lc]
  | cons x xs ih => cases b with
    | nil => simp at h
    | cons y ys =>
      have hx := ha x (by simp); have hy := hb y (by simp)
      have hs := ih ys (by simpa using h) (fun u hu => ha u (by simp [hu])) (fun u hu => hb u (by simp [hu]))
      simp only [List.zipWith_cons_cons,lc,List.map_cons,Nat.ofDigits_cons,Fin.val_add,Nat.mod_eq_of_lt (by omega : x.val+y.val<25)] at hs ⊢; omega
lemma zip_tail (a b : List D) (t u : D) (h : a.length=b.length) : (a++[t]).zipWith (·+·) (b++[u]) = a.zipWith (·+·) b ++ [t+u] := by
  induction a generalizing b with
  | nil => cases b <;> simp_all
  | cons x xs ih => cases b <;> simp_all
lemma split_two (a b : D) (c v : List D) (t : D) (hp : (a::b::c).Perm v) : key ((a::b::c)++[t]) ∈ (splits v t).flatMap cellKeys := by
  let x := max a b; let y := min a b
  have hh : [a,b].Perm [x,y] := by rcases le_total a b with h|h; simpa [x,y,max_eq_right h,min_eq_left h] using List.Perm.swap b a []; simp [x,y,max_eq_left h,min_eq_right h]
  have he : (x::y::c).Perm v := (hh.append_right c).symm.trans hp
  have h₁ : x ∈ v := he.mem_iff.mp (by simp)
  have h₂ : (y::c).Perm (v.erase x) := (he.trans (List.perm_cons_erase h₁)).cons_inv
  have h₃ : y ∈ v.erase x := h₂.mem_iff.mp (by simp)
  have h₄ : c.Perm ((v.erase x).erase y) := (h₂.trans (List.perm_cons_erase h₃)).cons_inv
  apply List.mem_flatMap.mpr; refine ⟨([x,y],(v.erase x).erase y,t),?_,mem_cell.mpr ⟨[a,b],c,hh,h₄,rfl⟩⟩
  apply List.mem_flatMap.mpr; refine ⟨x,List.mem_dedup.mpr h₁,List.mem_map.mpr ⟨y,List.mem_filter.mpr ⟨List.mem_dedup.mpr h₃,?_⟩,rfl⟩⟩
  simp [x,y,le_trans (min_le_left a b) (le_max_left a b)]
theorem lift_cover (d : Bool) {v : List D} {t : D} {c : Nat} (hc : c ∈ cellCodes) (h : v.Perm (lows c)) (ht : dig c 8=t) : key (v++[t]) ∈ (cells d).flatMap cellKeys := by
  subst t; cases d
  · apply List.mem_flatMap.mpr; exact ⟨fullCell c,List.mem_map.mpr ⟨c,hc,rfl⟩,mem_cell.mpr ⟨[],v,.refl _,h,rfl⟩⟩
  · have hl := h.length_eq; simp [lows] at hl
    cases v with
    | nil => simp at hl
    | cons a v => cases v with
      | nil => simp at hl
      | cons b v =>
        obtain ⟨r,hr,hw⟩ := List.mem_flatMap.mp (split_two a b v _ _ h)
        exact List.mem_flatMap.mpr ⟨r,List.mem_flatMap.mpr ⟨c,hc,hr⟩,hw⟩
end E8E7Sp1InstantonComplex.QuartWeights
