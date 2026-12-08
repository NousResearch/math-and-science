import Lemmas.QuarticSparseBridge
namespace E8So16InstantonComplex.QuarticSparse
open Sparse
open private slots from Lemmas.QuarticSparseEntries
abbrev PairTerm := Ax × Ax × ℤ
def relation (g : Gen) : List PairTerm := (List.finRange 128).filterMap fun j => let i := mate g j; let z := coef g j; if i<j ∧ z≠0 then some (i,j,z) else none
def place (d : Bool) (a b : Ax) (s : Slot) (q : PairTerm) : Option (Fin Size × ℤ) := let k := s.put (a,b,q.1,q.2.1); if good d k then some (ix k,s.sign*q.2.2) else none
lemma slot_cached (d a b g s) : (relation g).filterMap (place d a b s) = slotRow d a b g s := by
  unfold relation slotRow; rw [List.filterMap_filterMap]; apply List.filterMap_congr; intro j _
  have mono {i j : Ax} (h : good d (s.put (a,b,i,j))) : i<j := by
    cases s <;> first | exact h.1 | exact h.2.1 | exact h.2.2.1 | exact h.1.trans h.2.1 | exact h.2.1.trans h.2.2.1 | exact h.1.trans (h.2.1.trans h.2.2.1)
  by_cases hg : good d (s.put (a,b,mate g j,j))
  · have hm := mono hg; by_cases hz : coef g j = 0 <;> simp [atom,place,hg,hm,hz]
  · by_cases hp : mate g j < j ∧ coef g j ≠ 0 <;> simp [atom,place,hg,hp]
def cachedCol (d : Bool) (a b : Ax) (r : List PairTerm) : Row Size := (slots.flatMap (fun s => r.filterMap (place d a b s))).insertionSort (fun x y => x.1 ≤ y.1)
lemma cachedCol_ok (d c) : cachedCol d c.1.1.1 c.1.1.2 (relation c.2) = column d c := by simp only [cachedCol,column,slot_cached]
def runGen (d : Bool) (w : Weight 4) (g : Gen) := if feasible w g then
  let r := relation g
  ((List.finRange 128).filterMap (localCol w g)).map (fun c => cachedCol d c.1.1.1.1 c.1.1.1.2 r)
  else []
def fastInput (d : Bool) (w : Weight 4) := (List.finRange 120).flatMap (runGen d w)
lemma fast_eq (d w) : fastInput d w = input d w := by
  unfold fastInput input cols; rw [List.map_flatMap]; apply List.flatMap_congr; intro g _
  by_cases hf : feasible w g
  · simp only [runGen,hf,↓reduceIte]; apply List.map_congr_left; intro c hc
    obtain ⟨a,_,ha⟩ := List.mem_filterMap.mp hc
    have he : c.1.2 = g := by unfold localCol at ha; dsimp only at ha; split at ha <;> (try contradiction); split at ha <;> (try contradiction); cases ha; rfl
    rw [← he]; exact cachedCol_ok _ _
  · simp [runGen,hf]
theorem fast_replay (d w p r) (h : replay p (fastInput d w) = some r) : ((quarticBlockZ d w).map (Int.cast : ℤ → ℂ)).rank = r := rank_of_replay d w p r (by rwa [← fast_eq])
end E8So16InstantonComplex.QuarticSparse
