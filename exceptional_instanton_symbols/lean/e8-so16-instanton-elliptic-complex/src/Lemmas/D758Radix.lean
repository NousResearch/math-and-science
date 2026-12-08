import Lemmas.D758Recipe
import Lemmas.BigDelRadix
namespace E8So16InstantonComplex.D758
open RelLoss Sparse QuarticSparse
abbrev Key := RelLoss.Id
def coeff (e : Eqn) (k : Key) := (if k=e.1 then e.2.1 else 0) - val e.2.2 k
def tag (s : List Eqn) (k : Key) := BigDel.kr 16384 (s.map (fun e => coeff e k))
def dot (x : Row Size) (f : Key → ℤ) := (x.map (fun p => p.2*f p.1)).sum
def err (x : Row Size) (e : Eqn) := e.2.1 * val x e.1 - combine x e.2.2
private lemma dot_add (x : Row Size) (f g : Key → ℤ) (a : ℤ) : dot x (fun k => f k + a*g k) = dot x f + a * dot x g := by
  induction x with | nil => simp [dot] | cons p t ih => simp only [dot,List.map_cons,List.sum_cons] at *; rw [ih]; ring
private lemma dot_delta (x : Row Size) (k : Key) (c : ℤ) : dot x (fun j => if j=k then c else 0) = c*val x k := by
  induction x with | nil => simp [dot,val] | cons p t ih => obtain ⟨j,b⟩ := p; simp only [dot,List.map_cons,List.sum_cons,val] at *; rw [ih]; by_cases h : j=k <;> simp [h,Ne.symm]; ring
private lemma dot_rhs (x y : Row Size) : dot x (fun i => val y i) = combine x y := by
  induction y with
  | nil => simp [dot,val,combine]
  | cons p t ih => obtain ⟨k,c⟩ := p; have h := dot_add x (fun j => if j=k then c else 0) (fun j => val t j) 1; simp only [one_mul,dot_delta,ih] at h; exact h
private lemma tag_eq (x : Row Size) (s : List Eqn) : dot x (tag s) = BigDel.kr 16384 (s.map (err x)) := by
  induction s with
  | nil => simp [tag,BigDel.kr,dot]
  | cons e t ih =>
    have he : dot x (coeff e) = err x e := by change dot x (fun k => (if k=e.1 then e.2.1 else 0) - val e.2.2 k) = _; have a := dot_add x (fun k => if k=e.1 then e.2.1 else 0) (fun k => val e.2.2 k) (-1); simpa [err,dot_delta,dot_rhs,sub_eq_add_neg] using a
    change dot x (fun k => coeff e k + 16384 * tag t k) = err x e + 16384*BigDel.kr 16384 (t.map (err x))
    rw [dot_add,he,ih]
def nrm (x : Row Size) : ℤ := (x.map fun p => |p.2|).sum
private lemma vb (x : Row Size) (k : Key) : |val x k| ≤ nrm x := by
  induction x with
  | nil => simp [val,nrm]
  | cons p x ih => obtain ⟨j,a⟩ := p; change |(if k=j then a else 0)+val x k| ≤ |a|+nrm x; apply (abs_add_le ..).trans; apply add_le_add _ ih; split <;> simp
private lemma cb (x y : Row Size) (h : nrm x ≤ 128) : |combine x y| ≤ nrm y * 128 := by
  induction y with
  | nil => simp [combine,nrm]
  | cons p y ih => obtain ⟨j,b⟩ := p; change |b*val x j + combine x y| ≤ (|b|+nrm y)*128; rw [add_mul]; apply (abs_add_le ..).trans; rw [abs_mul]; exact add_le_add (mul_le_mul_of_nonneg_left ((vb x j).trans h) (abs_nonneg _)) ih
private lemma bd (x : Row Size) (e : Eqn) (h : nrm x ≤ 128) (he : |e.2.1| + nrm e.2.2 ≤ 127) : |err x e| < 16384 := by
  unfold err; apply (abs_sub _ _).trans_lt; rw [abs_mul]; have a := mul_le_mul_of_nonneg_left ((vb x e.1).trans h) (abs_nonneg e.2.1); have b := cb x e.2.2 h; linarith
abbrev covered (k : Key) := keep k || free.contains k || (eqs.map Prod.fst).contains k
def ok (v : Key → ℤ) (x : Row Size) := decide (nrm x ≤ 128) && (x.all fun p => covered p.1) && (dot x v == 0)
theorem valid_of (v : Key → ℤ) (hv : v = tag eqs) (x : Row Size) (hx : ok v x) : valid free eqs x := by
  obtain ⟨⟨hn,hc⟩,hz⟩ := Bool.and_eq_true_iff.mp hx |>.imp_left Bool.and_eq_true_iff.mp
  rw [hv,beq_iff_eq,tag_eq] at hz
  have bounds : eqs.all (fun e => decide (|e.2.1| + nrm e.2.2 ≤ 127)) := by decide +kernel
  apply Bool.and_eq_true_iff.mpr; refine ⟨hc,List.all_eq_true.mpr ?_⟩; intro e he
  have mem : err x e ∈ eqs.map (err x) := List.mem_map.mpr ⟨e,he,rfl⟩
  have hh := BigDel.kr_zero (B:=16384) (by decide) (eqs.map (err x)) (by intro a ha; obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ha; exact abs_lt.mp (bd x p (of_decide_eq_true hn) (of_decide_eq_true (List.all_eq_true.mp bounds p hp)))) hz _ mem
  exact beq_iff_eq.mpr (sub_eq_zero.mp hh)
end E8So16InstantonComplex.D758
