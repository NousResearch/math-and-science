import Lemmas.QuartFullNextFast
namespace E8E7Sp1InstantonComplex.Replay.QuartNum.Radix
open Sparse Dep
set_option maxHeartbeats 600000
lemma radix {b : ℤ} (hb : 1 < b) (f : Nat → ℤ) (n : Nat) (hs : ∑ j ∈ Finset.range n, f j*b^j = 0) (hm : ∀ i<n, |f i| < b) : ∀ i<n, f i=0 := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ' (fun j => f j*b^j)] at hs
    simp only [pow_zero,mul_one,pow_succ,←mul_assoc,←Finset.sum_mul] at hs
    have hd : b ∣ f 0 := ⟨-(∑ j ∈ Finset.range n, f (j+1)*b^j),by linarith⟩
    have hz : f 0 = 0 := by
      by_contra hn
      have hh := Int.natAbs_le_of_dvd_ne_zero hd hn
      have hk : (b.natAbs:ℤ) ≤ ((f 0).natAbs:ℤ) := by exact_mod_cast hh
      rw [Int.natCast_natAbs,Int.natCast_natAbs,abs_of_pos (show 0<b by omega)] at hk
      exact (not_le_of_gt (hm 0 (by omega))) hk
    have ht : ∑ j ∈ Finset.range n, f (j+1)*b^j = 0 := by rw [hz,add_zero] at hs; exact (mul_eq_zero.mp hs).resolve_right (by omega)
    intro i hi; cases i with | zero => exact hz | succ i => exact ih (fun j => f (j+1)) ht (fun j hj => hm _ (by omega)) i (by omega)
def code (b : ℤ) (r : Row) : ℤ := (r.map (fun x => x.2*b^x.1)).sum
def mass (r : Row) : ℤ := (r.map (fun x => |x.2|)).sum
def tot (v : Nat → ℤ) : Row → ℤ
| [] => 0
| (i,x)::r => x*v i + tot v r
lemma code_sum (b : ℤ) (r : Row) (n : Nat) (h : ∀ x∈r, x.1<n) : code b r = ∑ j ∈ Finset.range n, val r j*b^j := by
  induction r with
  | nil => simp [code,val]
  | cons p r ih =>
    have hp := h p (.head _)
    change p.2*b^p.1+code b r = _
    rw [ih (fun x hx => h x (.tail _ hx))]
    simp only [val,List.map_cons,List.sum_cons,add_mul,Finset.sum_add_distrib,ite_mul,zero_mul]
    simp [hp]
lemma val_bound (r : Row) (j : Nat) : |val r j| ≤ mass r := by
  induction r with
  | nil => simp [mass,val]
  | cons p r ih =>
    change |(if p.1=j then p.2 else 0)+val r j| ≤ |p.2|+mass r
    apply (abs_add_le ..).trans; apply add_le_add _ ih; split_ifs <;> simp
lemma tot_bound (v u : Nat → ℤ) (r : Row) (h : ∀ i, |v i| ≤ u i) : |tot v r| ≤ tot u (r.map (fun p => (p.1,|p.2|))) := by
  induction r with
  | nil => simp [tot]
  | cons p r ih =>
    change |p.2*v p.1 + tot v r| ≤ |p.2| * u p.1+_
    exact (abs_add_le ..).trans (add_le_add (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (h _) (abs_nonneg _)) ih)
lemma tot_code (b : ℤ) (rs : List Row) (n : Nat) (h : ∀ i x, x ∈ item rs i → x.1<n) (r : Row) : tot (fun i => code b (item rs i)) r = ∑ j ∈ Finset.range n, tot (fun i => val (item rs i) j) r * b^j := by
  induction r with
  | nil => simp [tot]
  | cons p r ih =>
    rw [tot,code_sum _ _ n (h _),ih,Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro j _; rw [tot]; ring
lemma lin_val (rs : List Row) (r : Row) (j : Nat) : lin rs r j = (tot (fun i => val (item rs i) j) r : ℤ) := by
  induction r with
  | nil => simp [lin,tot]
  | cons p r ih => simp [lin,tot,vec,ih]
lemma zero {rs : List Row} {b : ℤ} (hb : 1<b) {r : Row} (hz : tot (fun i => code b (item rs i)) r = 0) (hm : tot (fun i => mass (item rs i)) (r.map (fun p => (p.1,|p.2|))) < b) : lin rs r = 0 := by
  funext j
  let n := (rs.flatten.map Prod.fst).sum+j+1
  have hn : ∀ i x, x ∈ item rs i → x.1<n := by
    intro i x hx
    unfold item at hx; cases he : rs[i]? with
    | none => simp [he] at hx
    | some rr =>
      have hr := List.mem_of_getElem? he
      have h := List.le_sum_of_mem (List.mem_map.mpr ⟨x,List.mem_flatten.mpr ⟨rr,hr,by simpa [he] using hx⟩,rfl⟩ : x.1 ∈ rs.flatten.map Prod.fst)
      dsimp [n]; omega
  rw [tot_code _ _ n hn] at hz
  have e := radix hb _ n hz (fun i _ => (tot_bound _ _ r (fun k => val_bound (item rs k) i)).trans_lt hm) j (by dsimp [n]; omega)
  simp [lin_val,e]
end E8E7Sp1InstantonComplex.Replay.QuartNum.Radix
