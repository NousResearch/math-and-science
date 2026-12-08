import Lemmas.Quart1036StructGen
namespace E8E7Sp1InstantonComplex.Replay.QuartNum.Q1036
open Sparse
set_option maxHeartbeats 1000000
open private vcons czero from Lemmas.SparseReplay
noncomputable def L (rs : List Row) := Fintype.linearCombination ℂ (fun i : Fin rs.length => vec (rs.get i))
lemma rangeL (rs : List Row) : LinearMap.range (L rs) = space rs := by
  rw [L,Fintype.range_linearCombination]; unfold space; congr 1; ext v; constructor
  · rintro ⟨i,rfl⟩; exact ⟨_,rs.get_mem i,rfl⟩
  · rintro ⟨r,hr,rfl⟩; obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hr; exact ⟨i,rfl⟩
lemma action (rs : List Row) (r : Row) : L rs (fun i => vec r i.val) = Dep.lin rs r := by
  induction r with
  | nil => rw [czero]; exact (L rs).map_zero
  | cons p tail ih =>
    rcases p with ⟨k,v⟩
    have he : (fun i : Fin rs.length => vec ((k,v)::tail) i.val) = (fun i => if k=i.val then (v:ℂ) else 0) + (fun i => vec tail i.val) := by ext i; simp [vec,vcons]
    rw [he,map_add,ih,Dep.lin]; congr 1
    by_cases hk : k < rs.length
    · let j : Fin rs.length := ⟨k,hk⟩
      change ∑ i : Fin rs.length, (if k=i.val then (v:ℂ) else 0) • _ = _
      rw [Finset.sum_eq_single j]
      · simp [j,Dep.item,List.getElem?_eq_getElem hk]
      · intro b _ hb; simp [show k ≠ b.val from fun he => hb (Fin.ext he.symm)]
      · simp
    · have ha : (fun i : Fin rs.length => if k=i.val then (v:ℂ) else 0) = 0 := by ext i; simp [show k ≠ i.val by have := i.isLt; omega]
      rw [ha,map_zero]; simp [Dep.item,List.getElem?_eq_none (by omega : rs.length ≤ k),czero]
lemma upperGiven (rs cs : List Row) (bounds : ∀ r ∈ cs, ∀ p ∈ r, p.1 < rs.length) (hz : ∀ r ∈ cs, (Dep.acc rs r).isEmpty = true) : Module.finrank ℂ (space rs) + Module.finrank ℂ (space cs) ≤ rs.length := by
  let v (i : Fin cs.length) : Fin rs.length → ℂ := fun j => vec (cs.get i) j.val
  let K := Submodule.span ℂ (Set.range v)
  have hK : K ≤ LinearMap.ker (L rs) := by apply Submodule.span_le.mpr; rintro _ ⟨i,rfl⟩; exact (action rs _).trans (Dep.zeroFast (hz _ (cs.get_mem i)))
  have pad (i : Fin cs.length) : Dual.pad rs.length (v i) = vec (cs.get i) := by
    ext j; by_cases h : j < rs.length
    · simp [Dual.pad,h,v]
    · have hu (p : Nat × ℤ) (hp : p ∈ cs.get i) : ¬ p.1=j := by intro e; exact h (e ▸ bounds _ (cs.get_mem i) p hp)
      simp only [Dual.pad,h,LinearMap.coe_mk,AddHom.coe_mk]; change 0 = (val (cs.get i) j : ℂ)
      unfold val; rw [List.sum_eq_zero (by intro z hz'; obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hz'; simp [hu p hp])]; simp
  have hd : Module.finrank ℂ (space cs) = Module.finrank ℂ K := by
    rw [← rangeL,L,Fintype.range_linearCombination,← Dual.span_pad v]
    exact congrArg (fun f : Fin cs.length → Nat → ℂ => Module.finrank ℂ (Submodule.span ℂ (Set.range f))) (funext pad).symm
  have hk := Submodule.finrank_mono hK
  have htotal := (L rs).finrank_range_add_finrank_ker
  rw [rangeL,Module.finrank_pi,Fintype.card_fin] at htotal
  omega
end E8E7Sp1InstantonComplex.Replay.QuartNum.Q1036
