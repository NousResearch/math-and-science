import Lemmas.D758Radix
namespace E8So16InstantonComplex.D758
open RelLoss Sparse QuarticSparse
abbrev Dict := Std.TreeMap Key ℤ
def inc (d : Dict) (k : Key) (z : ℤ) := d.insert k (d.getD k 0 + z)
private lemma inc_ok (d : Dict) (k j : Key) (z : ℤ) : (inc d j z).getD k 0 = (if k=j then z else 0) + d.getD k 0 := by
  simp only [inc,Std.TreeMap.getD_eq_getD_getElem?,Std.TreeMap.getElem?_insert,compare_eq_iff_eq]; by_cases h : k=j <;> simp [h,Ne.symm,add_comm]
def adds : Row Size → ℤ → Dict → Dict
| [], _, d => d
| (k,z)::t, p, d => adds t p (inc d k (p*z))
private lemma adds_ok (x : Row Size) (p : ℤ) (d : Dict) (k : Key) : (adds x p d).getD k 0 = p * val x k + d.getD k 0 := by
  induction x generalizing d with
  | nil => simp [adds,val]
  | cons q t ih => obtain ⟨j,z⟩ := q; rw [adds,ih,inc_ok,val]; split <;> ring
def build : List Eqn → ℤ → Dict → Dict
| [], _, d => d
| e::s,p,d => build s (16384*p) (adds e.2.2 (-p) (inc d e.1 (p*e.2.1)))
private lemma build_ok (s : List Eqn) (p : ℤ) (d : Dict) (k : Key) : (build s p d).getD k 0 = p * tag s k + d.getD k 0 := by
  induction s generalizing p d with
  | nil => simp [build,tag,BigDel.kr]
  | cons e t ih => rw [build,ih,adds_ok,inc_ok]; change _ = p*((if k=e.1 then e.2.1 else 0) - val e.2.2 k + 16384*tag t k) + d.getD k 0; split <;> ring
def v (k : Key) := (build eqs 1 ∅).getD k 0
theorem v_eq : v = tag eqs := by funext k; simpa [v] using build_ok eqs 1 ∅ k
end E8So16InstantonComplex.D758
