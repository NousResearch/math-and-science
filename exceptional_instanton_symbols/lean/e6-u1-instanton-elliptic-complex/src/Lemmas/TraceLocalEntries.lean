import Lemmas.TraceGradeBlocks
import Mathlib.Data.List.NodupEquivFin
namespace E6InstantonComplex.TraceGr
set_option maxRecDepth 8000
def axes := List.finRange 54
def items (g : G) := (axes.product axes).filter (fun p => decide (grade p = g))
private lemma itemsND (g : G) : (items g).Nodup := List.Nodup.filter _ (List.Nodup.product (List.nodup_finRange _) (List.nodup_finRange _))
private lemma memItems (g : G) (p : TFPos) : p ∈ items g ↔ grade p = g := by rcases p with ⟨i,k⟩; simp [items,axes]
def enum (g : G) : Fin (items g).length ≃ Fiber g := (List.Nodup.getEquiv (items g) (itemsND g)).trans (Equiv.subtypeEquivRight (memItems g))
def labels := (List.finRange 52).map (Sum.inl (β := Fin 27)) ++ (List.finRange 27).map Sum.inr
def suitable (g : G) := labels.filter (fun k => decide (wgGenGrade k = g))
private lemma nds : labels.Nodup := by decide +kernel
private lemma labset : labels.toFinset = Finset.univ := by ext k; cases k <;> simp [labels]
def localCross (p q : TFPos) := ((suitable (wgIndexGrade p.1 ^^^ wgIndexGrade q.2)).map (fun k => tfAlt k p.1 q.2 * tfAltDual k q.1 p.2)).sum
lemma localCross_eq (p q : TFPos) : localCross p q = tfCrossZ p.1 p.2 q.1 q.2 := by
  unfold localCross tfCrossZ suitable; rw [←List.sum_toFinset _ (nds.filter _),List.toFinset_filter,labset]; apply Finset.sum_filter_of_ne; intro k _ h; simp only [decide_eq_true_eq]; exact (wgSupport k _ _ (left_ne_zero_of_mul h)).symm
def localCZ (p q : TFPos) := localCross p q + tfSign p.1 * tfSign q.1 * localCross (tfMate p.1,p.2) (tfMate q.1,q.2)
def localZ (p q : TFPos) := 896*(tfBase p q+tfBase q p) - tfW q * (localCZ p q+localCZ q p)
theorem localZ_eq (p q : TFPos) : localZ p q = tfZ p q := by simp only [localZ,localCZ,localCross_eq,tfZ,tfDZ,tfCZ]
end E6InstantonComplex.TraceGr
