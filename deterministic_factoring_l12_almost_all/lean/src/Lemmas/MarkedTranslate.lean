import Lemmas.ShortMarkedRoot
import Lemmas.SmoothWindows
namespace V7
noncomputable section
def markedOrder (p : ℕ) [Fact p.Prime] (a b : ZMod p) : ℤ := (p:ℤ)+1+∑ x : ZMod p, quadraticChar (ZMod p) (x*(x^2+a*x+b))
def fiber (p : ℕ) [Fact p.Prime] (a : ZMod p) : Finset (ZMod p) := by
  classical
  exact Finset.univ.filter (fun b => b ≠ 0 ∧ ¬ IsSquare (a^2-4*b) ∧ ∃ h ∈ window p, markedOrder p a b = (h:ℤ))
def unmark {p : ℕ} [Fact p.Prime] (a b : ZMod p) : ZMod p × ZMod p := let r := a/3; (b-3*r^2, 2*r^3-r*b)
theorem markedTranslate {p : ℕ} [Fact p.Prime] (hp : 3<p) (A B : ZMod p) (hB : B≠0) (hd : disc A B ≠ 0) (h : ℕ) (hh : h ∈ window p) (ht : traceZ p A B = (p:ℤ)+1-h) : ∃ a : ZMod p, a≠0 ∧ ∃ b ∈ fiber p a, unmark a b = (A,B) := by
  classical
  obtain ⟨r,hr,hu⟩ := shortMarkedRoot hp A B hd h (Finset.mem_filter.mp hh).2.1 ht
  change r^3+A*r+B=0 at hr
  have h2 : (2:ZMod p)≠0 := by intro e; have h' := (ZMod.natCast_eq_zero_iff 2 p).mp e; have := Nat.le_of_dvd (by decide : 0<2) h'; omega
  have h3 : (3:ZMod p)≠0 := by intro e; have h' := (ZMod.natCast_eq_zero_iff 3 p).mp e; have := Nat.le_of_dvd (by decide : 0<3) h'; omega
  have hr0 : r≠0 := by rintro rfl; simp [hB] at hr
  let a := 3*r
  let b := 3*r^2+A
  have htr (x : ZMod p) : (x+r)^3+A*(x+r)+B = x*(x^2+a*x+b) := by dsimp [a,b];linear_combination hr
  have hb : b≠0 := by
    intro e; change 3*r^2+A=0 at e
    have eA : A = -3*r^2 := by linear_combination e
    rw [eA] at hr hd
    have eB : B = 2*r^3 := by linear_combination hr
    exact hd (by rw [eB]; unfold disc; ring)
  have hn : ¬ IsSquare (a^2-4*b) := by
    rintro ⟨v,hv⟩
    let x := (-a+v)/2
    have ex : x^2+a*x+b=0 := by dsimp [x];field_simp [h2];linear_combination -hv
    have H := hu (x+r) (show (x+r)^3+A*(x+r)+B=0 by rw [htr,ex,mul_zero])
    have ex0 : x=0 := by linear_combination H
    exact hb (by simpa [ex0] using ex)
  have hm : markedOrder p a b = h := by
    have eq := Equiv.sum_comp (Equiv.addRight r) (fun x : ZMod p => quadraticChar (ZMod p) (x^3+A*x+B))
    change (∑ x : ZMod p, quadraticChar (ZMod p) ((x+r)^3+A*(x+r)+B)) = _ at eq
    simp_rw [htr] at eq
    unfold markedOrder; rw [eq]; unfold traceZ at ht; linarith
  refine ⟨a,mul_ne_zero h3 hr0,b,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb,hn,h,hh,hm⟩,?_⟩
  have eq : a/3=r := by dsimp [a]; field_simp [h3]
  simp only [unmark,eq,Prod.mk.injEq]; dsimp [b]; constructor
  · ring
  · linear_combination -hr
end
end V7
