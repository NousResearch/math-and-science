import Lemmas.WedgeBridge
namespace F4Spin9InstantonObstruction.WT
def shifts : List I := [1,2,3,4,5,6,7,8,3,2,5,4,7,6,9,1,6,7,4,5,10,7,6,5,4,11,1,2,3,12,3,2,13,1,14,15]
def negs : List Nat := [27285,50745,44115,7905,29835,55335,45645,65280,41891,13878,18247,53970,36494,6939,38293,25957,36237,5911,46260,11822,14649,11051,20046,7453,30840,21331,22873,37779,13621,57825,14906,25443,35723,22102,10023,19789]
def shift (g : J) : I := shifts.getD g.val 0
def signed (g : J) (r c : I) : ℤ := if r = c ^^^ shift g then if (negs.getD g.val 0).testBit c.val then -1 else 1 else 0
def blk (s : T) := s.1 ^^^ s.2.1 ^^^ s.2.2
def pos (x : I) (g : J) := x ^^^ shift g
def b (x : I) (s : T) (g : J) := raw signed s (pos x g) g
set_option maxRecDepth 10000
set_option maxHeartbeats 0
lemma signed_eq (g : J) : ∀ r c : I, literal g r c = signed g r c := by fin_cases g <;> decide +kernel
lemma perm3 (i j k : I) : ((i ^^^ j) ^^^ k) = i ^^^ (j ^^^ k) ∧ (i ^^^ j ^^^ k) = j ^^^ (i ^^^ k) ∧ (i ^^^ j ^^^ k) = k ^^^ (i ^^^ j) := by revert i j k; decide +kernel
lemma cancel (i j : I) : i ^^^ (i ^^^ j) = j ∧ (i ^^^ j) ^^^ j = i ∧ i ^^^ j = j ^^^ i := by revert i j; decide +kernel
lemma off (x : I) (s : T) (g : J) (h : blk s ≠ x) : b x s g = 0 := by
  obtain ⟨i,j,k⟩ := s
  change i ^^^ j ^^^ k ≠ x at h
  have rule (v w q : I) (he : i ^^^ j ^^^ k = v ^^^ (w ^^^ q)) (hv : v = pos x g) : w ≠ q ^^^ shift g := by
    intro hw; apply h; rw [he,hv,hw, (cancel (q ^^^ shift g) q).2.2, (cancel q (shift g)).1]; exact (cancel x (shift g)).2.1
  have hi := rule i j k (perm3 i j k).1
  have hj := rule j i k (perm3 i j k).2.1
  have hk := rule k i j (perm3 i j k).2.2
  by_cases h0 : i = pos x g <;> by_cases h1 : j = pos x g <;> by_cases h2 : k = pos x g <;> simp_all [b,raw,signed]
def rows (x : I) : List T := (List.finRange 16).flatMap fun i => (List.finRange 16).filterMap fun j =>
  let k := (i ^^^ j) ^^^ x; if i < j ∧ j < k then some (i,j,k) else none
lemma key_mem (s : IncTuple 3) : key s ∈ rows (blk (key s)) := by
  let i := s.1 0; let j := s.1 1; let k := s.1 2
  have h0 : i < j := s.2 (by decide : (0 : Fin 3) < 1)
  have h1 : j < k := s.2 (by decide : (1 : Fin 3) < 2)
  apply List.mem_flatMap.mpr; refine ⟨i, List.mem_finRange _, ?_⟩
  apply List.mem_filterMap.mpr; refine ⟨j,List.mem_finRange _,?_⟩
  change (if i < j ∧ j < ((i ^^^ j) ^^^ ((i ^^^ j) ^^^ k)) then some (i,j,(i ^^^ j) ^^^ ((i ^^^ j) ^^^ k)) else none) = some (i,j,k)
  simp [(cancel (i ^^^ j) k).1,h0,h1]
end F4Spin9InstantonObstruction.WT
