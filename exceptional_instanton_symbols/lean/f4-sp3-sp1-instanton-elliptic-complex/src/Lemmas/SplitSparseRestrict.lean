import Lemmas.SplitDefs
namespace F4Sp3Sp1InstantonComplex
def primSupport : Fin 14 → List (Fin 20 × ℤ) := ![[(5,1)],[(6,1)],[(7,1)],[(8,1)],[(11,1)],[(12,1)],[(13,1)],[(14,1)],[(4,1),(9,-1)],[(10,1),(15,-1)],[(0,1),(18,-1)],[(1,1),(19,-1)],[(2,1),(16,-1)],[(3,1),(17,-1)]]
theorem primSupport_spec : ∀ (i : Fin 14) (a : Fin 20), unprim a i = ((primSupport i).map (fun p => if a = p.1 then p.2 else 0)).sum := by decide +kernel
private theorem sparseSum {A : Type*} [Fintype A] [DecidableEq A] (l : List (A × ℤ)) (f : A → ℤ) : (∑ i, ((l.map (fun p => if i = p.1 then p.2 else 0)).sum) * f i) = (l.map (fun p => p.2 * f p.1)).sum := by
  induction l with
  | nil => simp
  | cons p l ih => rcases p with ⟨x,b⟩; simp [add_mul,Finset.sum_add_distrib,ite_mul,ih]
def sparseRestrict (M : Fin 20 → Fin 20 → ℤ) (i j : Fin 14) := ((primSupport i).map (fun p => p.2 * ((primSupport j).map (fun q => q.2 * M p.1 q.1)).sum)).sum
theorem sparseRestrict_spec (M : Fin 20 → Fin 20 → ℤ) (i j : Fin 14) : restrict14 M i j = sparseRestrict M i j := by
  unfold restrict14 sparseRestrict
  simp_rw [primSupport_spec, mul_assoc, ← Finset.mul_sum]
  rw [sparseSum]
  congr 1
  apply List.map_congr_left
  intro p hp
  congr 1
  simp_rw [mul_comm (M _ _)]
  rw [sparseSum]
noncomputable def fastSplitEntry (g : Fin 24) (i j : Fin 28) : ℤ := if h : g.val < 21 then
  if i.val < 14 ∧ 14 ≤ j.val then sparseRestrict (fun a b => (sp3Lift20 ⟨g.val,h⟩ a b).1 + (sp3Lift20 ⟨g.val,h⟩ a b).2) (ix14 i) (ix14 j) else 0
  else if g.val = 21 then if i.val < 14 ∧ j.val = i.val+14 then (if i.val<8 then 1 else 2) else 0
  else if (g.val = 22 ∧ j.val < 14) ∨ (g.val = 23 ∧ 14 ≤ i.val) then sparseRestrict quatJ20 (ix14 i) (ix14 j) else 0
theorem fastSplitEntry_spec (g : Fin 24) (i j : Fin 28) : splitEntry g i j = fastSplitEntry g i j := by simp only [splitEntry,fastSplitEntry,sparseRestrict_spec]
end F4Sp3Sp1InstantonComplex
