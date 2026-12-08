import Lemmas.QcDelZerosExt
import Lemmas.QcDelTiny
namespace E7Su8InstantonComplex.QcDelSum
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
set_option Elab.async false
def rest : List (ℕ × ℕ) := [(111113333,15),(111122333,44),(111131333,15),(111132233,44),(111141233,4),(111142223,12),(111221333,44),(111222233,113),(111230333,4),(111231233,44),(111232223,113),(111240233,1),(111241133,4),(111241223,12),(111242222,34),(111330233,4),(111331133,15),(111331223,44),(111332222,113),(111340223,1),(111341123,4),(111341222,12),(112220333,12),(112221233,113),(112222223,282),(112230233,12),(112231133,44),(112231223,112),(112232222,278),(112240133,1),(112240223,3),(112241123,12),(112241222,33),(112330133,4),(112330223,12),(112331123,43),(112331222,108),(112340123,1),(112340222,3),(112341113,4),(112341122,11),(113330123,4),(113330222,12),(113331113,14),(113331122,39),(113340122,1),(113341112,3),(122220233,34),(122221133,113),(122221223,278),(122222222,671),(122230133,12),(122230223,33),(122231123,108),(122231222,261),(122240123,3),(122240222,9),(122241113,12),(122241122,29),(122330123,11),(122330222,29),(122331113,39),(122331122,91),(122340113,1),(122340122,2),(122341112,7),(123330113,3),(123330122,7),(123331112,23),(123340112,0),(123341111,0),(133330112,0),(133331111,0)]
def tab := qcInherited66 ++ rest
def codeOf (k : List ℤ) := k.foldl (fun (n : ℕ) z => 10*n+z.toNat) 1
def atKey (k : List ℤ) := tab.find? (fun p => p.1 == codeOf k)
def score (k : List ℤ) := if k.sum != 16 then 0 else match atKey k with
  | some p => if qcDec p.1 == k then p.2 else 200000
  | none => if double k || (qcSort (qcRep k) == qcDec 101113334) then 0 else 200000
private lemma picked {k p} (h : atKey k = some p) : p ∈ tab := List.mem_of_find?_eq_some h
attribute [local irreducible] atKey rest qcInherited66 double qcRepRank qcBlock qcRep qcDec qcSort
lemma score_right {k} (hl : k.length = 8) (hs : score k < 200000) (hr : qcAllDel rest) : qcRepRank true k = score k := by
  by_cases sm : k.sum = 16
  · cases e : atKey k with
    | none =>
      by_cases d : double k = true
      · simpa [score,sm,e,d] using doubleZero k d
      · by_cases s : qcSort (qcRep k) = qcDec 101113334
        · simpa [score,sm,e,d,s] using excZero k s
        · simp [score,sm,e,d,s] at hs
    | some p =>
      obtain ⟨i,r⟩ := p; by_cases eq : qcDec i = k
      · rw [show score k = r by simp [score,sm,e,eq]]; subst k; rcases List.mem_append.mp (picked e) with h|h; exact qc_inherited66_ranks _ _ h; exact hr _ h
      · simp [score,sm,e,eq] at hs
  · simpa [score,sm] using massZero k hl sm
def hh : List (List ℤ × ℕ) := eval% hist
lemma hh_eq : hist = hh := by decide +kernel
def row (p : List ℤ × ℕ) := p.2 * (hh.map (fun q => q.2*score (p.1++q.1))).sum
def goodrow (p : List ℤ × ℕ) := hh.all (fun q => let k := p.1++q.1; decide (k.length = 8 ∧ score k < 200000))
end E7Su8InstantonComplex.QcDelSum
