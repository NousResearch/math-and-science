import Lemmas.Data
import Lemmas.WedgeEntries
import Lemmas.WedgeRawRank
namespace G2So4InstantonObstruction
namespace WElim
def flist : (k : ℕ) → List (Fin k → Fin 8)
  | 0 => [Fin.elim0]
  | k+1 => ((List.finRange 8).product (flist k)).map (fun p => Fin.cons p.1 p.2)
lemma flist_all {k : ℕ} (f : Fin k → Fin 8) : f ∈ flist k := by
  induction k with
  | zero => simp [flist, Subsingleton.elim f Fin.elim0]
  | succ k ih =>
    apply List.mem_map.mpr
    exact ⟨(f 0, Fin.tail f), List.mem_product.mpr ⟨List.mem_finRange _, ih _⟩, Fin.cons_self_tail f⟩
def tlist (k : ℕ) : List (IncTuple k) := ((flist k).filter (fun x => StrictMono x)).attachWith StrictMono (by intro x hx; simpa using (List.mem_filter.mp hx).2)
lemma tlist_all {k : ℕ} (t : IncTuple k) : t ∈ tlist k := by simp [tlist, List.mem_attachWith, flist_all, t.2]
def tt := tlist 3
def row := tt.get
def baseIdx := (List.finRange 8).product (List.finRange 6)
def joinIdx := (tlist 2).map Sum.inr ++ baseIdx.map Sum.inl
def baseVec (p : Fin 8 × Fin 6) : Vector WR tt.length := Vector.ofFn fun k => wcalc p.1 (entry p.2) (row k)
def joinVec (i : Fin 8) : (Fin 8 × Fin 6) ⊕ IncTuple 2 → Vector WR tt.length := Sum.elim baseVec (fun u => Vector.ofFn fun k => wcalc i (delta u) (row k))
lemma baseIdx_all (p : Fin 8 × Fin 6) : p ∈ baseIdx := List.mem_product.mpr ⟨List.mem_finRange _,List.mem_finRange _⟩
lemma joinIdx_all (p : (Fin 8 × Fin 6) ⊕ IncTuple 2) : p ∈ joinIdx := by cases p <;> simp [joinIdx, List.mem_map, baseIdx_all, tlist_all]
lemma toCounts : Module.finrank ℝ W3 = count (baseIdx.map baseVec) ∧ ∀ i : Fin 8, Module.finrank ℝ ↥(W3 ⊔ LinearMap.range (wedge1 (k := 2) (stdBasis i))) = count (joinIdx.map (joinVec i)) := by
  have sur : Function.Surjective row := fun t => List.get_of_mem (l := tt) (tlist_all t)
  constructor
  · rw [wedgeMatrixRanks.1]
    apply raw_rank row sur weval weval_inj _ _ _ baseIdx_all
    intro j k; simp only [baseVec, Vector.get_ofFn]; apply wcalc_ok _ _ _ (entry_ok _)
  intro i; rw [wedgeMatrixRanks.2 i]
  apply raw_rank row sur weval weval_inj _ _ _ joinIdx_all
  intro j k; cases j with
  | inl p => simp only [joinVec, Sum.elim_inl, baseVec, Vector.get_ofFn]; apply wcalc_ok _ _ _ (entry_ok _)
  | inr u => simp only [joinVec, Sum.elim_inr, Vector.get_ofFn]; apply wcalc_ok _ _ _ (delta_ok _)
end WElim
end G2So4InstantonObstruction
