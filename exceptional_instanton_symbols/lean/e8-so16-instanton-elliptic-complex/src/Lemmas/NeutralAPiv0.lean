import Lemmas.NeutralOne
namespace E8So16InstantonComplex.Neutral
set_option maxHeartbeats 15000000
set_option maxRecDepth 30000
set_option Elab.async false
def bankA : Bank := neutralBank 0
def freeA : List ℕ := neutralFree 0
lemma slice_all {α} (l : List α) (f : α → Bool) (a b : ℕ) (h : ((l.drop a).take b).all f) (ht : (l.drop (a+b)).all f) : (l.drop a).all f := by
  have hh := List.take_append_drop b (l.drop a); rw [← hh,List.all_append]; simp [h,List.drop_drop,ht]
def pivA (a b : ℕ) := ((bankA.items.drop a).take b).all (pivotOK 0 freeA bankA)
def erasedA (a b : ℕ) := (((erased 0).drop a).take b).all (fun k => red bankA 816 817 (getR k) == some [])
theorem pivA0 : pivA 0 160 := by decide +kernel
end E8So16InstantonComplex.Neutral
