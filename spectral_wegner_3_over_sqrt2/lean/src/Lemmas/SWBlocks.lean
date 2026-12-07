import Lemmas.SWBase

-- A bin of width m cannot contain both ends of a modular shift s
-- if both s and its complementary shift are at least m.
private theorem swBlockShift (v m r s : ℕ) (hm : 0 < m) (hr : r < v)
    (hs : m ≤ s) (hvs : s + m ≤ v) : r / m ≠ ((r + s) % v) / m := by
  have step (x y : ℕ) (h : x + m ≤ y) : x / m < y / m := by
    have H := Nat.div_le_div_right (c := m) h
    rw [Nat.add_div_right _ hm] at H
    omega
  by_cases h : r + s < v
  · rw [Nat.mod_eq_of_lt h]
    exact ne_of_lt (step r (r+s) (by omega))
  · have H : (r+s)%v = r+s-v := by
      rw [Nat.mod_eq_sub_mod (by omega : v ≤ r+s), Nat.mod_eq_of_lt (by omega : r+s-v < v)]
    rw [H]
    exact ne_of_gt (step (r+s-v) r (by omega))

theorem swCircularBlocks (v a : ℕ) (ha : 1 ≤ a) (hv : a ≤ v) :
    ∃ f : Fin v → Fin (swF v a), ∀ i j, i ≠ j → swCirc v i.val j.val < a → f i ≠ f j := by
  let m := v / a
  have hm : 0 < m := Nat.div_pos hv ha
  have hma : a * m ≤ v := Nat.mul_div_le v a
  have hv0 : 0 < v := by omega
  let c (x : ℕ) := ((x*m)%v)/m
  have bound (x : ℕ) : c x < swF v a := by
    change ((x*m)%v)/m < (v+m-1)/m
    apply (Nat.lt_div_iff_mul_lt hm).2
    have := Nat.div_mul_le_self ((x*m)%v) m
    have := Nat.mod_lt (x*m) hv0
    omega
  have next (x d : ℕ) (hd : 0 < d) (hda : d < a) : c x ≠ c (x+d) := by
    have hs : m ≤ d*m := by simpa using Nat.mul_le_mul_right m hd
    have hvs : d*m+m ≤ v := by
      simpa only [Nat.succ_mul] using (Nat.mul_le_mul_right m hda).trans hma
    simpa only [c, Nat.add_mul, Nat.mod_add_mod] using
      swBlockShift v m ((x*m)%v) (d*m) hm (Nat.mod_lt _ hv0) hs hvs
  have period (x : ℕ) : c (x+v) = c x := by simp only [c, Nat.add_mul, Nat.add_mul_mod_self_left]
  have ordered (x y : ℕ) (hxy : x < y) (hy : y < v) (he : c x = c y) : a ≤ swCirc v x y := by
    have h₁ : a ≤ y-x := by
      by_contra! h
      exact next x (y-x) (by omega) h (by simpa only [show x+(y-x)=y by omega] using he)
    have h₂ : a ≤ v-(y-x) := by
      by_contra! h
      apply next y (v-(y-x)) (by omega) h
      rw [show y+(v-(y-x))=x+v by omega, period]
      exact he.symm
    simpa only [swCirc, Nat.sub_eq_zero_of_le hxy.le, Nat.zero_add, le_min_iff] using And.intro h₁ h₂
  refine ⟨fun i => ⟨c i.val, bound i.val⟩, ?_⟩
  intro i j hij hc he
  have he' : c i.val = c j.val := congrArg Fin.val he
  rcases lt_trichotomy i.val j.val with h | h | h
  · exact (not_lt_of_ge (ordered _ _ h j.isLt he')) hc
  · exact hij (Fin.ext h)
  · have hw := ordered _ _ h i.isLt he'.symm
    have hs : swCirc v j.val i.val = swCirc v i.val j.val := by simp only [swCirc, Nat.add_comm]
    exact (not_lt_of_ge (hs ▸ hw)) hc
