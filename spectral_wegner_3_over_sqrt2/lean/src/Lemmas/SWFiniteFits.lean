import Lemmas.SWBase

namespace SWFC

-- A witness p is shared by all n in [l,r]. To pay b colors we require
-- d full blocks, each of width at least the slot separation swA.
private def cand (k t b l r p : ℕ) : Bool :=
  let d := swCd p b
  let a := p/d
  decide (r*(t+1) ≤ p*(2*t+4) ∧ p ≤ l ∧ 0 < d ∧ p ≤ b*d ∧
          (2*p > r ∨ (t ≤ a ∧ p*(k-2*t) ≤ (a-t)*l)) ∧
          (2*p ≤ l ∨ (1 ≤ a ∧ p*(k-2) ≤ (a-1)*l)))

private def region (k t w q l r : ℕ) : Bool :=
  let c := swCd r q
  let b := w-c
  decide (c ≤ w) && ([swCd (r*(t+1)) (2*t+4),3*b,l/2,r/2+1].any (cand k t b l r))

private def cover (k t w q l r : ℕ) : ℕ → Bool
  | 0 => false
  | fuel+1 => region k t w q l r || (if l=r then decide ((k=5 ∧ l=17) ∨ (k=7 ∧ l=23) ∨ (k=9 ∧ l=29)) else
    let m := (l+r)/2
    cover k t w q l m fuel && cover k t w q (m+1) r fuel)

private def row (k : ℕ) : Bool :=
  [1,2,3,4].all fun B => [2,3,4,5].all fun q => cover k (swT k B) (swW k B) q (q*(k+1)) ((q+1)*(k+1)-1) 11

private theorem cdUpper {x y c : ℕ} (hy : 0 < y) (h : x ≤ c*y) : swCd x y ≤ c := by
  unfold swCd
  apply Nat.le_of_lt_succ
  apply (Nat.div_lt_iff_lt_mul hy).2
  rw [Nat.succ_mul]
  omega

private theorem cdCovers (x y : ℕ) (hy : 0 < y) : x ≤ swCd x y * y := by
  unfold swCd
  have := Nat.lt_div_mul_add (a := x+y-1) hy
  omega

private theorem candSound {k B b l r p n : ℕ} (hl : l ≤ n) (hr : n ≤ r) (hn : 0 < n)
    (ht : 1 ≤ swT k B) (h : cand k (swT k B) b l r p = true) :
    n*(swT k B+1) ≤ p*(2*swT k B+4) ∧ p ≤ n ∧ 1 ≤ swA n k (swT k B) p ∧
      swA n k (swT k B) p ≤ p ∧ swF p (swA n k (swT k B) p) ≤ b := by
  let t := swT k B
  let d := swCd p b
  let a := p/d
  obtain ⟨hden,hpl,hd,hbd,hL,hH⟩ := of_decide_eq_true h
  change 0 < d at hd
  change p ≤ b*d at hbd
  change 2*p > r ∨ (t ≤ a ∧ p*(k-2*t) ≤ (a-t)*l) at hL
  change 2*p ≤ l ∨ (1 ≤ a ∧ p*(k-2) ≤ (a-1)*l) at hH
  have ha : 1 ≤ swA n k t p ∧ swA n k t p ≤ a := by
    unfold swA
    split
    · obtain ⟨ht',hm⟩ := hL.resolve_left (by omega)
      have hc := cdUpper hn (hm.trans (Nat.mul_le_mul_left (a-t) hl))
      change 1 ≤ t at ht
      omega
    · obtain ⟨ha',hm⟩ := hH.resolve_left (by omega)
      have hc := cdUpper hn (hm.trans (Nat.mul_le_mul_left (a-1) hl))
      omega
  have ha' : swA n k t p ≤ p := ha.2.trans (Nat.div_le_self p d)
  have hd' : d ≤ p / swA n k t p := (Nat.le_div_iff_mul_le ha.1).2 (by
    rw [Nat.mul_comm]; exact (Nat.le_div_iff_mul_le hd).1 ha.2)
  refine ⟨(Nat.mul_le_mul_right _ hr).trans hden,hpl.trans hl,ha.1,ha',?_⟩
  exact cdUpper (lt_of_lt_of_le hd hd') (hbd.trans (Nat.mul_le_mul_left b hd'))

private theorem regionSound {k B l r n q : ℕ} (hl : l ≤ n) (hr : n ≤ r) (hn : 0 < n)
    (hq : q = n/(k+1)) (hqp : 0 < q) (ht : 1 ≤ swT k B)
    (h : region k (swT k B) (swW k B) q l r = true) : ∃ p, swFits n k B p := by
  obtain ⟨hw,hh⟩ := Bool.and_eq_true_iff.mp h
  have hw' : swCd r q ≤ swW k B := of_decide_eq_true hw
  obtain ⟨p,_,hp⟩ := List.any_eq_true.mp hh
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := candSound hl hr hn ht hp
  have fc : swF n (k+1) ≤ swCd r q := by
    unfold swF
    rw [← hq]
    exact cdUpper hqp (hr.trans (cdCovers r q hqp))
  exact ⟨p,h₁,h₂,h₃,h₄,by omega⟩

private theorem coverSound {k B l r n q : ℕ} (f : ℕ) (hl : l ≤ n) (hr : n ≤ r) (hn : 0 < n)
    (hq : q = n/(k+1)) (hqp : 0 < q) (ht : 1 ≤ swT k B)
    (h : cover k (swT k B) (swW k B) q l r f = true) : swExc k n ∨ ∃ p, swFits n k B p := by
  induction f generalizing l r with
  | zero => simp [cover] at h
  | succ f ih =>
    rw [cover, Bool.or_eq_true] at h
    rcases h with h | h
    · exact Or.inr (regionSound hl hr hn hq hqp ht h)
    · split at h
      · have he : l = n := by omega
        subst n
        left
        unfold swExc
        exact of_decide_eq_true h
      · obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp h
        by_cases hm : n ≤ (l+r)/2
        · exact ih hl hm h₁
        · exact ih (by omega) hr h₂

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem certificate : (List.range' 5 495).all row = true := by decide +kernel

end SWFC

theorem swFiniteFits (k n B : ℕ) (hk : 5 ≤ k ∧ k < 500) (hn : 2*k+2 ≤ n ∧ n < 6*(k+1)) (hb : 1 ≤ B ∧ B ≤ 4) : swExc k n ∨ ∃ p, swFits n k B p := by
  have hrow := List.all_eq_true.mp SWFC.certificate k (List.mem_range'.2 ⟨k-5, by omega, by omega⟩)
  let q := n / (k+1)
  have hq₁ : 2 ≤ q := (Nat.le_div_iff_mul_le (by omega : 0 < k+1)).2 hn.1
  have hq₂ : q < 6 := (Nat.div_lt_iff_lt_mul (by omega : 0 < k+1)).2 hn.2
  have hmB : B ∈ [1,2,3,4] := by simp; omega
  have hmq : q ∈ [2,3,4,5] := by simp; omega
  have hc := List.all_eq_true.mp (List.all_eq_true.mp hrow B hmB) q hmq
  have hl : q*(k+1) ≤ n := Nat.div_mul_le_self ..
  have hr : n ≤ (q+1)*(k+1)-1 := by
    have hh := Nat.lt_div_mul_add (a := n) (by omega : 0 < k+1)
    change n < q * (k+1) + (k+1) at hh
    rw [Nat.add_mul, Nat.one_mul]
    omega
  exact SWFC.coverSound 11 hl hr (by omega) rfl (by omega) (by unfold swT; split <;> omega) hc
