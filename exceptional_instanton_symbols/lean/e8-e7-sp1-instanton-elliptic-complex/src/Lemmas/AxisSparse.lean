import Lemmas.AxisAssembly
import Lemmas.CubicGlobalBridge
namespace E8E7Sp1InstantonComplex.AxisSparse
abbrev U := Fin 112
abbrev G := Fin 136
abbrev Q := Fin 9
abbrev Key := U × U
def canon (p : Key) : Key := (min p.1 p.2,max p.1 p.2)
def mv (q : Q) (p : Key) : Key := (axMove q p.1,axMove q p.2)
def unpackTerm (p : Replay.PairTerm) : Key := (Fin.ofNat 112 p.1,Fin.ofNat 112 p.2.1)
def supp (g : G) : List Key := (Replay.pairs g).map unpackTerm
def tests (q : Q) (g : G) : List Key := (supp g).map (fun p => canon (mv q p)) ++ (supp (axCert q g).2 ++ (if axExtra q g = 0 then [] else supp 6))
def go (q : Q) (g : G) : Bool := (tests q g).all fun p => decide (AxTest q g p.1 p.2)
private lemma c_lt {i j : U} (h : i < j) : canon (i,j) = (i,j) := by simp [canon,min_eq_left h.le,max_eq_right h.le]
private lemma c_gt {i j : U} (h : j < i) : canon (i,j) = (j,i) := by simp [canon,min_eq_right h.le,max_eq_left h.le]
private lemma c_swap (i j : U) : canon (j,i) = canon (i,j) := by simp [canon,min_comm j i,max_comm j i]
private lemma eneg (g : G) (i j : U) : axEntry g j i = -axEntry g i j := by
  rcases lt_trichotomy i j with h|rfl|h
  · simp [axEntry,h,not_lt.mpr h.le]
  · simp [axEntry]
  · simp [axEntry,h,not_lt.mpr h.le]
private lemma transCanon (q : Q) (i j : U) : canon (mv q (canon (mv q (i,j)))) = canon (i,j) := by
  rcases le_total (axMove q i) (axMove q j) with h|h
  · simp only [mv,canon,min_eq_left h,max_eq_right h,axMoveInv q i,axMoveInv q j]
  · change canon (mv q (min (axMove q i) (axMove q j),max (axMove q i) (axMove q j))) = _
    rw [min_eq_right h,max_eq_left h]
    simpa only [mv,axMoveInv q i,axMoveInv q j] using c_swap i j
private lemma coversLT {g : G} {i j : U} (hlt : i < j) (hn : axEntry g i j ≠ 0) : (i,j) ∈ supp g := by
  let v : ℤ := bSign i * splitOp g (flipIx i) j
  have he : axEntry g i j = v := by simp [axEntry,hlt,v]
  have hv : v ≠ 0 := fun hz => hn (he.trans hz)
  have hm : (i.val,j.val,v) ∈ Replay.pairsSpec g := by
    apply List.mem_flatMap.mpr
    refine ⟨i,List.mem_finRange _,List.mem_filterMap.mpr ⟨j,List.mem_finRange _,?_⟩⟩
    change (if i < j then (if v = 0 then none else some (i.val,j.val,v)) else none) = some _
    rw [ite_eq_left hlt,ite_eq_right hv]
  rw [← Replay.pairs_eq] at hm
  exact List.mem_map.mpr ⟨_,hm,by simp [unpackTerm]⟩
private lemma covers {g : G} {i j : U} (hn : axEntry g i j ≠ 0) : canon (i,j) ∈ supp g := by
  rcases lt_trichotomy i j with h|rfl|h
  · rw [c_lt h]; exact coversLT h hn
  · exact (hn (by simp [axEntry])).elim
  · rw [c_gt h]; exact coversLT h (by rw [eneg g i j]; exact neg_ne_zero.mpr hn)
private lemma unpackLT {q : Q} {g : G} (hg : go q g = true) {i j : U} (hlt : i < j) : AxTest q g i j := by
  by_cases hp : (i,j) ∈ tests q g
  · exact of_decide_eq_true ((List.all_eq_true.mp hg) (i,j) hp)
  · have hL : axEntry g (axMove q i) (axMove q j) = 0 := by
      by_contra hz
      apply hp
      exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨_,covers hz,(transCanon q i j).trans (c_lt hlt)⟩))
    have hM : axEntry (axCert q g).2 i j = 0 := by
      by_contra hz
      exact hp (List.mem_append.mpr (.inr (List.mem_append.mpr (.inl (coversLT hlt hz)))))
    by_cases hz : axExtra q g = 0
    · simp [AxTest,hL,hM,hz]
    · have h6 : axEntry 6 i j = 0 := by
        by_contra h6n
        apply hp
        apply List.mem_append.mpr
        right
        apply List.mem_append.mpr
        right
        rw [ite_eq_right hz]; exact coversLT hlt h6n
      simp [AxTest,hL,hM,h6]
theorem all_of_sparse (hg : ∀ q g, go q g = true) (k : ℕ) (m : U) : splitRank k (axis m) = splitRank k (axis 0) := by
  apply axis_symmetry_of_checks _ k m
  intro q g i j
  rcases lt_trichotomy i j with h|rfl|h
  · exact unpackLT (hg q g) h
  · simp [AxTest,axEntry]
  · have H := unpackLT (hg q g) h
    unfold AxTest at H ⊢
    rw [eneg g (axMove q j) (axMove q i),eneg (axCert q g).2 j i,eneg 6 j i]
    linear_combination -H
end E8E7Sp1InstantonComplex.AxisSparse
