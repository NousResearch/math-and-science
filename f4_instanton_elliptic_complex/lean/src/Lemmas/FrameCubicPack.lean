import Lemmas.FrameThreeCubicRational
namespace F4InstantonComplex.FrameCert
def radix : ℤ := 2^48
def enc {α} : List α → (α → ℤ) → ℤ
| [], _ => 0
| x::t, f => f x + radix * enc t f
def pack : List ℤ → ℤ
| [] => 0
| a::t => a + radix * pack t
private theorem pack_map {α} (l : List α) (f : α → ℤ) : pack (l.map f) = enc l f := by induction l <;> simp [pack,enc, *]
private theorem enc_add {α} (l : List α) (f g : α → ℤ) : enc l (fun i=> f i + g i) = enc l f + enc l g := by induction l <;> simp [enc, *]; ring
private theorem enc_mul {α} (l : List α) (c : ℤ) (f : α → ℤ) : enc l (fun i=> c * f i) = c * enc l f := by induction l <;> simp [enc, *]; ring
private theorem enc_zero {α} (l : List α) : enc l (fun _=>0) = 0 := by induction l <;> simp [enc, *]
private theorem enc_sum {α β} (l : List α) (m : List β) (f : β → α → ℤ) : (m.map fun k => enc l (f k)).sum = enc l (fun j => (m.map fun k=> f k j).sum) := by induction m <;> simp [enc_zero,enc_add, *]
private theorem enc_diff {α} (l : List α) (f g k : α → ℤ) : enc l (fun j=> 32*f j-g j-192*k j) = 32*enc l f - enc l g - 192*enc l k := by induction l <;> simp [enc, *]; ring
private theorem enc_inj_zero {α} (l : List α) (f : α → ℤ) (h : enc l f=0) (bd : ∀ i∈l, |f i| < radix) : ∀ i∈l, f i = 0 := by
  induction l with
  | nil => simp
  | cons a t ih =>
    change f a + radix * enc t f = 0 at h
    have a0 := Int.eq_zero_of_abs_lt_dvd (show radix ∣ f a from ⟨-enc t f,by linear_combination h⟩) (bd a (by simp))
    have hz : enc t f=0 := by rw [a0,zero_add,mul_eq_zero] at h; exact h.resolve_left (by decide : radix ≠ 0)
    simpa [a0] using ih hz (fun i hi=>bd i (List.mem_cons_of_mem _ hi))
private theorem sum_bound {α} (l : List α) (f : α → ℤ) (C : ℤ) (h : ∀ i∈l, |f i| ≤ C) : |(l.map f).sum| ≤ l.length*C := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
    calc _ ≤ |f a| + |(t.map f).sum| := abs_add_le ..
         _ ≤ C + t.length*C := add_le_add (h a (by simp)) (ih (fun i hi=>h i (List.mem_cons_of_mem _ hi)))
         _ = _ := by ring
private def vd (r v : List ℤ) := (r.zipWith (·*·) v).sum
private theorem dot_enc (l : List IJK) (i : IJK) (f : IJK → IJK → ℤ) : vd (l.map (iz3 i)) (l.map fun k=>enc l (f k)) = enc l (fun j=>(l.map fun k=>iz3 i k * f k j).sum) := by
  simp only [vd,List.zipWith_map,List.zipWith_self,←enc_mul,enc_sum]
private def rows (l : List IJK) := l.map fun i => l.map (iz3 i)
private def firstV (l : List IJK) := (rows l).map pack
private def appV (l : List IJK) (v : List ℤ) := (rows l).map fun r => vd r v
private theorem first_spec (l : List IJK) : firstV l = l.map fun i=>enc l (iz3 i) := by simp [firstV,rows,List.map_map,Function.comp_def,pack_map]
private theorem second_spec (l : List IJK) : appV l (firstV l) = l.map fun i=>enc l (blockSq l i) := by rw [first_spec]; simp only [appV,rows,List.map_map,Function.comp_def,dot_enc]; rfl
private theorem third_spec (l : List IJK) : appV l (appV l (firstV l)) = l.map fun i=>enc l (blockCu l i) := by rw [second_spec]; simp only [appV,rows,List.map_map,Function.comp_def,dot_enc]; rfl
private theorem bounds (l : List IJK) (len : l.length ≤ 100) (bd : ∀ i ∈ l, ∀ j ∈ l, |iz3 i j| ≤ 100) (i : IJK) (hi : i ∈ l) (j : IJK) (hj : j ∈ l) : |32*blockSq l i j - blockCu l i j - 192*iz3 i j| < radix := by
  have hn : (l.length : ℤ) ≤ 100 := by exact_mod_cast len
  have sqb (a) (ha : a ∈ l) (b) (hb : b ∈ l) : |blockSq l a b| ≤ 1000000 := by
    apply le_trans (sum_bound l _ 10000 (fun k hk=>?_)); omega
    rw [abs_mul]; exact mul_le_mul (bd a ha k hk) (bd k hk b hb) (abs_nonneg _) (by decide)
  have cub : |blockCu l i j| ≤ 10000000000 := by
    apply le_trans (sum_bound l _ 100000000 (fun k hk=>?_)); omega
    rw [abs_mul]; exact mul_le_mul (bd i hi k hk) (sqb k hk j hj) (abs_nonneg _) (by decide)
  have hs := abs_le.mp (sqb i hi j hj); have hc := abs_le.mp cub; have he := abs_le.mp (bd i hi j hj)
  rw [abs_lt]; norm_num [radix]; omega

def cubicPackTest (h : Nat) : Bool := let l := g3 h; let rs := rows l; let v := rs.map pack; let w := rs.map fun r => vd r v; let u := rs.map fun r=>vd r w; decide (l.length ≤ 100) && rs.all (fun r => r.all fun z => decide (|z| ≤ 100)) && (u == w.zipWith (fun x y=>32*x-192*y) v)
theorem cubicPack_sound (h : ℕ) (H : cubicPackTest h = true) : BlockCubicOK h := by
  let l := g3 h
  change (decide (l.length ≤ 100) && (rows l).all (fun r => r.all fun z => decide (|z| ≤ 100)) && (appV l (appV l (firstV l)) == (appV l (firstV l)).zipWith (fun x y=>32*x-192*y) (firstV l))) = true at H
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at H
  rcases H with ⟨⟨len,bd⟩,hp⟩
  have eb (i) (hi : i∈l) (j) (hj : j∈l) : |iz3 i j| ≤ 100 := by
    exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp bd _ (List.mem_map_of_mem hi)) _ (List.mem_map_of_mem hj))
  rw [third_spec,second_spec,first_spec,List.zipWith_map,List.zipWith_self] at hp
  intro i hi j hj
  have eq := List.map_inj_left.mp hp i hi
  have he : enc l (fun j=>32*blockSq l i j - blockCu l i j -192*iz3 i j) = 0 := by rw [enc_diff]; omega
  have hh := enc_inj_zero l _ he (bounds l len eb i hi) j hj
  change 32*blockSq l i j -blockCu l i j -192*iz3 i j = 0 at hh
  exact sub_eq_zero.mp hh
end F4InstantonComplex.FrameCert
