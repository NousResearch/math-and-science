import Lemmas.Del730Literal
open Lean Elab Term Meta
namespace E8So16InstantonComplex.Del730
open Sparse QuarticSparse E8So16InstantonComplex.Stream
set_option maxHeartbeats 15000000
set_option maxRecDepth 30000
set_option Elab.async false
abbrev RR := Row 816
abbrev ST := Trie RR
def resid (t : ST) (i : Fin 816) : RR := (t.find i.val).getD [(i,4)]
def rowDiff (q : ℕ × RR) : RR := blend 4 (-1) [(Fin.ofNat 816 q.1,1)] q.2
def syn (t : ST) : RR → RR | [] => [] | (i,z)::r => blend z 1 (resid t i) (syn t r)
lemma unit_vec (i : Fin 816) (a : ℤ) : vec [(i,a)] = (a:ℂ) • vec [(i,(1:ℤ))] := by ext k; simp only [vec,val,Int.cast_ite,Int.cast_one,Int.cast_zero,add_zero,Pi.smul_apply,smul_eq_mul]; split <;> simp
private lemma component (t : ST) (i : Fin 816) : (4:ℂ) • vec [(i,(1:ℤ))] - vec (resid t i) ∈ space (t.items.map rowDiff) := by
  unfold resid; cases h : t.find i.val with
  | none => simp [unit_vec i 4]
  | some v => have hm := mem_space (List.mem_map_of_mem (f:=rowDiff) (t.found _ _ h)); simpa [rowDiff,vec_blend,sub_eq_add_neg] using hm
lemma accum (t : ST) (r : RR) : (4:ℂ) • vec r - vec (syn t r) ∈ space (t.items.map rowDiff) := by
  induction r with
  | nil => have hz : vec (n:=816) [] = 0 := by ext; simp [vec,val]
           simp [syn,hz]
  | cons p r ih =>
    obtain ⟨i,z⟩ := p
    have hv : vec ((i,z)::r) = (z:ℂ) • vec [(i,(1:ℤ))] + vec r := by rw [← unit_vec]; ext k; simp [vec,val]
    rw [hv,syn,vec_blend]; simp only [Int.cast_one,one_smul]
    convert (space _).add_mem ((space (t.items.map rowDiff)).smul_mem (z:ℂ) (component t i)) ih using 1; module
lemma syn_bound (t : ST) (l : List RR) (h : l.all (fun r => (syn t r).isEmpty)) : Module.finrank ℂ (space l) ≤ t.items.length := by
  apply (Submodule.finrank_mono (t:=space (t.items.map rowDiff)) ?_).trans
  · rw [← mat_rank_space]; simpa using Matrix.rank_le_card_height (mat (t.items.map rowDiff))
  · apply space_le.mpr; intro r hr; have he := List.isEmpty_iff.mp (List.all_eq_true.mp h r hr)
    have hz : vec (n:=816) [] = 0 := by ext; simp [vec,val]
    have hm := accum t r; rw [he,hz,sub_zero] at hm; exact ((space _).smul_mem_iff (by norm_num : (4:ℂ) ≠ 0)).mp hm
private def reduceB (b : List RR) : List (ℕ × RR) := Id.run do
  let mut d : Std.TreeMap ℕ RR := ∅
  let mut out : List (ℕ × RR) := []
  for r in b.reverse do
    let mut v := r
    for (i,_) in r.tail! do
      if let some y := d[i.val]? then
        let a := y.head!.2; let z := val v i
        if z != 0 then v := primitive (blend a (-z) v y)
    d := d.insert r.head!.1.val v
    let c := (-4 : ℤ) / v.head!.2
    out := (r.head!.1.val,scale c v.tail!) :: out
  return out
elab "del730Reduced" : term => quoteTree (reduceB (rows (run (priority cut) ∅).get!))
def basisT : ST := del730Reduced
lemma countT : basisT.items.length = 730 := by decide +kernel
def band (k n : ℕ) := ((cut.drop k).take n).all (fun r => (syn basisT r).isEmpty)
lemma band0 : band 0 500 = true := by decide +kernel
end E8So16InstantonComplex.Del730
