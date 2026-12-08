import Lemmas.QuartNumPackedChunks
namespace E8E7Sp1InstantonComplex.Replay.QuartNum.Dep
open Sparse
open private cadd czero from Lemmas.SparseReplay
def item (rs : List Row) (i : Nat) : Row := rs[i]?.getD []
def comb (rs : List Row) : Row → Row
| [] => []
| (i,v)::xs => addS v (item rs i) (comb rs xs)
def lin (rs : List Row) : Row → (Nat → ℂ)
| [] => 0
| (i,v)::xs => (v:ℂ) • vec (item rs i) + lin rs xs
lemma vec_comb (rs : List Row) (r : Row) : vec (comb rs r) = lin rs r := by
  induction r with | nil => exact czero | cons p r ih => simp only [comb,lin,cadd,ih]
lemma lin_mem (rs : List Row) (r : Row) (S : Submodule ℂ (Nat → ℂ)) (h : ∀ p ∈ r, vec (item rs p.1) ∈ S) : lin rs r ∈ S := by
  induction r with
  | nil => exact S.zero_mem
  | cons p r ih => exact S.add_mem (S.smul_mem _ (h p (.head _))) (ih (fun q hq => h q (.tail _ hq)))
def test (rs : List Row) (k : Nat) (r : Row) := match r with
| [] => false
| (i,v)::xs => i == k && v != 0 && xs.all (fun p => p.1 < k) && (comb rs r).isEmpty
lemma covered {rs : List Row} {k : Nat} {r : Row} (S : Submodule ℂ (Nat → ℂ)) (hs : ∀ j < k, vec (item rs j) ∈ S) (ht : test rs k r = true) : vec (item rs k) ∈ S := by
  cases r with
  | nil => contradiction
  | cons p xs =>
    rcases p with ⟨i,v⟩
    simp only [test,Bool.and_eq_true_iff,beq_iff_eq,bne_iff_ne,List.all_eq_true,decide_eq_true_eq,List.isEmpty_iff] at ht
    obtain ⟨⟨⟨rfl,hv⟩,hl⟩,hz⟩ := ht
    have he := vec_comb rs ((i,v)::xs); rw [hz,czero] at he
    have hx := lin_mem rs xs S (fun q hq => hs q.1 (hl q hq))
    apply (S.smul_mem_iff (by exact_mod_cast hv : (v:ℂ) ≠ 0)).mp
    exact (S.add_mem_iff_left hx).mp (by rw [show (v:ℂ) • vec (item rs i) + lin rs xs = 0 from he.symm]; exact S.zero_mem)
lemma upper {rs : List Row} {n : Nat} (keep : List Nat) (hn : rs.length ≤ n) (h : ∀ i : Fin n, i.val ∈ keep ∨ ∃ r, test rs i.val r = true) : Module.finrank ℂ (space rs) ≤ keep.length := by
  let f (i : Fin keep.length) := vec (item rs (keep.get i))
  let S := Submodule.span ℂ (Set.range f)
  have allI (i : Nat) (hi : i<n) : vec (item rs i) ∈ S := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      rcases h ⟨i,hi⟩ with hk|⟨r,hr⟩
      · obtain ⟨j,hj⟩ := List.mem_iff_get.mp hk; exact Submodule.subset_span ⟨j,congrArg (fun k => vec (item rs k)) hj⟩
      · exact covered S (fun j hj => ih j hj (by omega)) hr
  have : Module.Finite ℂ S := Module.Finite.span_of_finite ℂ (Set.finite_range f)
  have hle : space rs ≤ S := Submodule.span_le.mpr (by rintro _ ⟨r,hr,rfl⟩; obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hr; simpa [item,List.getElem?_eq_getElem i.isLt] using allI i.val (by omega))
  exact (Submodule.finrank_mono hle).trans (by simpa [S,Set.finrank] using finrank_range_le_card (R:=ℂ) f)
def ker (rs : List Row) := Id.run do
  let mut t : Std.TreeMap Nat (Row × Row) := ∅
  let mut dep : List Row := []
  for (r,i) in rs.zipIdx do
    let mut x := addS 1 r []
    let mut y : Row := [(i,1)]
    for _ in [:rs.length+1] do
      match x with
      | [] => dep := y.reverse::dep; break
      | (k,v)::_ => match t[k]? with
        | none => t := t.insert k (x,y); break
        | some (q,a) =>
          let u := q.head!.2; let g : Int := Int.gcd u v
          x := addS (-(v/g)) q (addS (u/g) x [])
          y := addS (-(v/g)) a (addS (u/g) y [])
  return dep
def piv (cs : List Row) := cs.map (fun r => r.head!.1)
def keep (cs : List Row) (n : Nat) := (List.range n).filter (fun k => !(piv cs).contains k)
lemma upperC {rs cs : List Row} {n : Nat} (hn : rs.length ≤ n) (good : ∀ r ∈ cs, test rs r.head!.1 r = true) : Module.finrank ℂ (space rs) ≤ (keep cs n).length := by
  apply upper _ hn; intro i; by_cases h : i.val ∈ piv cs
  · obtain ⟨r,hr,he⟩ := List.mem_map.mp h; exact Or.inr ⟨r,he ▸ good r hr⟩
  · exact Or.inl (List.mem_filter.mpr ⟨List.mem_range.mpr i.isLt,by simpa using h⟩)
end E8E7Sp1InstantonComplex.Replay.QuartNum.Dep
