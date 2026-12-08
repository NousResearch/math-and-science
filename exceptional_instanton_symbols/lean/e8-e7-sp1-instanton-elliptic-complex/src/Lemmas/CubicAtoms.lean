import Lemmas.CubicPacking
import Lemmas.RankSlices
namespace E8E7Sp1InstantonComplex.CubicDictionary
def atom (p : IncTuple 2 × ℤ) : Replay.PairTerm := ((p.1.val 0).val,(p.1.val 1).val,p.2)
private lemma fl {A B} (f:A→Option B) (l : List A) : l.filterMap f = (l.map (fun x => (f x).toList)).flatten := by
  induction l with
  | nil => rfl
  | cons a l ih => cases h : f a <;> simp [h,ih]
private lemma fl2 {A B} (f:A→List B) (l : List A) : l.flatMap f = (l.map f).flatten := by induction l <;> simp_all
lemma pairsSpec_atom (g : G) : (twoRow g).map atom = Replay.pairsSpec g := by
  simp only [twoRow,Replay.pairsSpec,List.map_flatten,List.map_ofFn,List.finRange,fl,fl2,Function.comp_def]
  apply congrArg List.flatten; apply congrArg List.ofFn; funext i; apply congrArg List.flatten; apply congrArg List.ofFn; funext j
  change List.map atom (if h : i<j then (if q g i j = 0 then [] else [(twoTuple i j h,q g i j)]) else []) = (if i<j then (if q g i j=0 then none else some (i.val,j.val,q g i j)) else none).toList
  by_cases h : i<j <;> by_cases hz : q g i j=0 <;> simp [h,hz,atom,twoTuple]
end E8E7Sp1InstantonComplex.CubicDictionary
