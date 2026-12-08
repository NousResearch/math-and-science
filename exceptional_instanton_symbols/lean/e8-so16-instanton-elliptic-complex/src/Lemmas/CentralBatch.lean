import Lemmas.CentralReplay
namespace E8So16InstantonComplex.Central
open QuarticSparse Sparse
open private qauto from Lemmas.QuarticAutoElim
def pred (c : A) := let k := (BitVec.ofNat 8 c.val).cpop.toNat; match min k (8-k) with | 0 => 35 | 1 => 0 | 2 => 22 | 3 => 14 | _ => 19
def baseRows := List.ofFn raw
def filterRows (c : A) (base : List (Row Size)) := base.map fun l => l.filter (fun z => keep c z.1)
lemma input_fast (c : A) : input36 c = filterRows c baseRows := by simp only [filterRows,baseRows,List.map_ofFn,input36,Function.comp_def]; rfl
def search36 (base : List (Row Size)) (c : A) := qauto (pred c) ((filterRows c base).map boxed) == some (pred c)
lemma search_ok (c : A) (h : search36 baseRows c = true) : Module.finrank ℂ (Sector c) = pred c := by apply checked; unfold check36; rw [input_fast]; exact beq_iff_eq.mp h
set_option maxHeartbeats 4500000
set_option maxRecDepth 20000
lemma pred_total : ∑ c, pred c = 2100 := by rw [← List.sum_ofFn]; decide +kernel
end E8So16InstantonComplex.Central
