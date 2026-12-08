import Lemmas.SplitSparseRestrict
namespace F4Sp3Sp1InstantonComplex
def pivotLo : Fin 24 → Fin 28 := ![0,0,0,0,0,1,1,2,2,4,4,14,0,0,0,1,1,2,2,3,4,4,5,6]
def pivotHi : Fin 24 → Fin 28 := ![7,14,15,16,18,14,15,14,16,14,18,21,22,24,26,22,24,22,26,22,24,26,24,26]
private theorem pivot_lt : ∀ i, pivotLo i < pivotHi i := by decide +kernel
def pivotTuple (i : Fin 24) : IncTuple 2 := ⟨![pivotLo i,pivotHi i], Fin.strictMono_iff_lt_succ.mpr (by intro j; fin_cases j; exact pivot_lt i)⟩
def pivotDual : Fin 24 → List (Fin 24 × ℤ) := ![[(1,1),(10,-1)],[(4,1),(9,-1)],[(4,1),(9,1)],[(1,1),(8,-1)],[(3,1),(7,-1)],[(3,1),(7,1)],[(1,1),(6,-1)],[(2,1),(5,-1)],[(2,1),(5,1)],[(18,-1),(21,1)],[(18,-1),(21,-1)],[(14,1),(23,1)],[(14,1),(23,-1)],[(16,1),(20,-1)],[(16,1),(20,1)],[(13,-1),(22,-1)],[(13,-1),(22,1)],[(15,-1),(17,1)],[(15,-1),(17,-1)],[(12,1),(19,1)],[(12,1),(19,-1)],[(1,-1),(6,1),(8,1),(10,1)],[(0,-1)],[(11,-1)]]
def pivotDiag (i : Fin 24) : ℤ := if i.val < 9 then 2 else if i.val < 21 then 4 else if i.val = 21 then 2 else 1
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem split_pivot_cert : ∀ i j : Fin 24, ((pivotDual i).map (fun p => p.2 * splitEntry j (pivotLo p.1) (pivotHi p.1))).sum = if j = i then pivotDiag i else 0 := by
  simp only [fastSplitEntry_spec]
  decide +kernel
end F4Sp3Sp1InstantonComplex
