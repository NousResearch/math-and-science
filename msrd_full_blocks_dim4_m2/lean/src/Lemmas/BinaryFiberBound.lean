import Mathlib

/-- A quadratic with nonzero leading coefficient has at most two roots in any finset. -/
private theorem srFiberQuadraticRootBound {F : Type} [Field F] (a b c : F) (ha : a ≠ 0)
    (s : Finset F) (hs : ∀ x ∈ s, a*x^2+b*x+c=0) : s.card ≤ 2 := by
  by_contra! h
  obtain ⟨x,hx,y,hy,z,hz,hxy,hxz,hyz⟩ := Finset.two_lt_card.mp h
  have hlin (u v : F) (hu : u ∈ s) (hv : v ∈ s) (huv : u ≠ v) : a*(u+v)+b = 0 := by
    apply (mul_eq_zero.mp (show (u-v)*(a*(u+v)+b)=0 by linear_combination hs u hu - hs v hv)).resolve_left (sub_ne_zero.mpr huv)
  exact hyz (sub_eq_zero.mp ((mul_eq_zero.mp (show a*(y-z)=0 by linear_combination hlin x y hx hy hxy - hlin x z hx hz hxz)).resolve_left ha))

/-- The companion to `[x:1]` is `[-(a*x+b):a]`. When `a = 0` it is infinity. -/
private theorem srFiberQuadraticCompanion {F : Type} [Field F] (a b c x : F)
    (hx : a*x^2+b*x+c=0) (hd : b^2-4*a*c ≠ 0) : a = 0 ∨ ∃ y : F, y ≠ x ∧ a*y^2+b*y+c=0 := by
  by_cases ha : a = 0
  · exact Or.inl ha
  right
  refine ⟨-(a*x+b)/a, ?_, ?_⟩
  · intro h
    have he := (div_eq_iff ha).mp h
    have hlin : 2*a*x+b=0 := by linear_combination -he
    apply hd
    calc
      b^2-4*a*c = (2*a*x+b)^2 := by linear_combination -4*a*hx
      _ = 0 := by rw [hlin]; ring
  · field_simp [ha]
    linear_combination a*hx

/-- Count fibers of a single map on the projective line, allowing a deficit of one at each bad value. -/
private theorem srFiberCardCount {F : Type} [Field F] [Fintype F] (f : Option F → F)
    (bad : Finset F) (hbad : bad.card ≤ 2) (hone : ∀ r : F, r ≠ 0 → ∃ p, f p = r)
    (htwo : ∀ r : F, r ≠ 0 → r ∉ bad → ∃ p q, f p = r ∧ f q = r ∧ p ≠ q) : Fintype.card F ≤ 5 := by
  classical
  let s : Finset F := Finset.univ.erase 0
  let fib (r : F) := Finset.univ.filter (fun p : Option F => f p = r)
  have hcount : ∀ r ∈ s, 2 ≤ (fib r).card + (if r ∈ bad then 1 else 0) := by
    intro r hr
    have hn : r ≠ 0 := (Finset.mem_erase.mp hr).1
    by_cases h : r ∈ bad
    · obtain ⟨p,hp⟩ := hone r hn
      simp [h]
      exact ⟨p, by simp [fib,hp]⟩
    · obtain ⟨p,q,hp,hq,hpq⟩ := htwo r hn h
      have hc : 1 < (fib r).card := Finset.one_lt_card.mpr ⟨p,by simp [fib,hp],q,by simp [fib,hq],hpq⟩
      simp [h]; omega
  have hsum := Finset.sum_le_sum hcount
  rw [Finset.sum_add_distrib, Finset.sum_boole] at hsum
  have hsmall : (s.filter (· ∈ bad)).card ≤ 2 := le_trans (Finset.card_le_card (by intro r hr; exact (Finset.mem_filter.mp hr).2)) hbad
  have htotal : (∑ r ∈ s, (fib r).card) ≤ Fintype.card F + 1 := by
    rw [show (∑ r ∈ s, (fib r).card) = _ from Finset.sum_card_fiberwise_eq_card_filter Finset.univ s f]
    simpa using Finset.card_filter_le Finset.univ (fun p : Option F => f p ∈ s)
  have hs : s.card = Fintype.card F - 1 := Finset.card_erase_of_mem (Finset.mem_univ _)
  simp only [Finset.sum_const, nsmul_eq_mul, Nat.cast_id] at hsum
  omega

theorem srBinaryFiber {F : Type} [Field F] [Fintype F] (A B C D E : F) (hA : A ≠ 0) (hdisc : B^2-4*A*C ≠ 0) (han : ∀ z : F, A*z^2+B*z+C ≠ 0) (hs : ∀ r : Fˣ, ∃ z : F, z^2+D*z+E=(r : F)*(A*z^2+B*z+C)) : Fintype.card F ≤ 5 := by
  classical
  let f : Option F → F
    | none => 1/A
    | some z => (z^2+D*z+E)/(A*z^2+B*z+C)
  let disc (r : F) := (D-r*B)^2-4*(1-r*A)*(E-r*C)
  let bad := Finset.univ.filter (fun r : F => disc r = 0)
  have hbad : bad.card ≤ 2 := by
    apply srFiberQuadraticRootBound (B^2-4*A*C) (4*C+4*A*E-2*D*B) (D^2-4*E) hdisc
    intro r hr
    have h := (Finset.mem_filter.mp hr).2
    change (D-r*B)^2-4*(1-r*A)*(E-r*C)=0 at h
    linear_combination h
  have hroot (r : F) (hr : r ≠ 0) : ∃ z : F, f (some z) = r := by
    obtain ⟨z,hz⟩ := hs (Units.mk0 r hr)
    exact ⟨z, (div_eq_iff (han z)).mpr hz⟩
  have hquot (z r : F) : f (some z) = r ↔ (1-r*A)*z^2+(D-r*B)*z+(E-r*C)=0 := by
    change (z^2+D*z+E)/(A*z^2+B*z+C)=r ↔ _
    rw [div_eq_iff (han z)]
    constructor <;> intro h <;> linear_combination h
  apply srFiberCardCount f bad hbad
  · intro r hr
    obtain ⟨z,hz⟩ := hroot r hr
    exact ⟨some z,hz⟩
  · intro r hr hgood
    obtain ⟨z,hz⟩ := hroot r hr
    have hd : disc r ≠ 0 := by simpa [bad] using hgood
    rcases srFiberQuadraticCompanion _ _ _ z ((hquot z r).mp hz) hd with ha | ⟨y,hyz,hy⟩
    · exact ⟨none,some z,(div_eq_iff hA).mpr (sub_eq_zero.mp ha),hz,by simp⟩
    · exact ⟨some y,some z,(hquot y r).mpr hy,hz,fun h => hyz (Option.some.inj h)⟩
