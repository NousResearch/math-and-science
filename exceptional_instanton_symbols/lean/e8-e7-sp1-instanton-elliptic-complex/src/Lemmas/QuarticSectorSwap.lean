import Lemmas.QuarticFast
namespace E8E7Sp1InstantonComplex.Replay
set_option maxRecDepth 8192
private def put3 (k i j : ℕ) (v : ℤ) : Option (ℕ × ℤ) := if k < i then some (add3 k i j,v) else if i < k ∧ k < j then some (add3 i k j,-v) else if j < k then some (add3 i j k,v) else none
private def negTerm (p : ℕ × ℤ) := (p.1,-p.2)
private lemma unpack4 {a i j k : ℕ} (hi : i<112) (hj : j<112) (v : ℤ) : insert4 a (add3 i j k,v) = (if a < i then some (add4 a i j k,v) else if i < a ∧ a < j then some (add4 i a j k,-v) else if j < a ∧ a < k then some (add4 i j a k,v) else if k < a then some (add4 i j k a,-v) else none) := by
  unfold insert4 add3; simp only; rw [show (i+112*(j+112*k))%112=i by omega,show (i+112*(j+112*k))/112%112=j by omega,show (i+112*(j+112*k))/(112*112)=k by omega]
set_option maxHeartbeats 2000000 in
private lemma swapTerm {a b i j : ℕ} (ha : a<112) (hb : b<112) (hi : i<112) (hj : j<112) (hij : i < j) (v : ℤ) : (put3 b i j v).bind (insert4 a) = ((put3 a i j v).bind (insert4 b)).map negTerm := by
  unfold put3
  split_ifs <;> simp only [Option.bind_some,Option.bind_none,Option.map_none,unpack4 ha hi,unpack4 hb hi,unpack4 hi ha,unpack4 hi hb,unpack4 hi hj] <;> (repeat' first | (split_ifs <;> try omega)) <;> first | rfl | simp [negTerm]
private lemma validPair {g : G} {i j : ℕ} {v : ℤ} (h : (i,j,v) ∈ pairs g) : i<j ∧ j<112 := by
  rw [pairs_eq] at h; obtain ⟨x,_,hx⟩ := List.mem_flatMap.mp h; obtain ⟨y,_,hy⟩ := List.mem_filterMap.mp hx
  split at hy
  · dsimp only at hy; split at hy
    · contradiction
    · cases hy; exact ⟨by assumption,y.isLt⟩
  · contradiction
private lemma swapRows (d : Bool) (g : G) (a b : ℕ) (ha : a<112) (hb : b<112) : row4 d g a b = (row4 d g b a).map negTerm := by
  by_cases hda : (d && a == 0) = true
  · simp only [Bool.and_eq_true,beq_iff_eq] at hda; rcases hda with ⟨rfl,rfl⟩; simp [row4,row3]
  by_cases hdb : (d && b == 0) = true
  · simp only [Bool.and_eq_true,beq_iff_eq] at hdb; rcases hdb with ⟨rfl,rfl⟩; simp [row4,row3,hda]
  rw [row4,ite_eq_right hda,row4,ite_eq_right hdb]; simp only [row3,List.map_filterMap,List.filterMap_filterMap]
  apply List.filterMap_congr; rintro ⟨i,j,v⟩ hp
  have ⟨hij,hj⟩ := validPair hp
  have hs := swapTerm ha hb (Nat.lt_trans hij hj) hj hij v
  change (if d && (i == 0 || b == 0) then none else put3 b i j v).bind (insert4 a) = ((if d && (i == 0 || a == 0) then none else put3 a i j v).bind (insert4 b)).map negTerm
  cases d <;> by_cases he : i=0 <;> simp_all
private lemma vecNeg (r : Sparse.Row) : Sparse.vec (r.map negTerm) = -Sparse.vec r := by
  funext n; change ((Sparse.val (r.map negTerm) n : ℤ) : ℂ) = -((Sparse.val r n : ℤ) : ℂ)
  suffices Sparse.val (r.map negTerm) n = -Sparse.val r n by simp [this]
  induction r with
  | nil => simp [Sparse.val]
  | cons p r ih => by_cases hp : p.1=n <;> simp_all [Sparse.val,negTerm,List.map_map,Function.comp_def,add_comm]
theorem row4_swap (d : Bool) (g : G) (a b : ℕ) (ha : a<112) (hb : b<112) : Sparse.vec (row4 d g a b) = -Sparse.vec (row4 d g b a) := by rw [swapRows d g a b ha hb, vecNeg]
end E8E7Sp1InstantonComplex.Replay
