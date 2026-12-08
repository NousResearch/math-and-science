import Lemmas.WalshSparseColumns

namespace Spin10InstantonComplex
open SparseRank

theorem wKey_range_iff {k : ℕ} (r : WKey) : r ∈ Set.range (@wKey k) ↔ r.card = k := by
  constructor
  · rintro ⟨t,rfl⟩
    rw [wKey,Finset.card_image_of_injective _ t.2.injective,Finset.card_univ,Fintype.card_fin]
  · intro h
    exact ⟨⟨r.orderEmbOfFin h,(r.orderEmbOfFin h).strictMono⟩,r.image_orderEmbOfFin_univ h⟩

theorem wKey_weight {k : ℕ} (t : IncTuple k) : ∑ i ∈ wKey t, weightSlot i = weightRow t :=
  Finset.sum_image t.2.injective.injOn

private theorem wSeed_card (g : WG) (p : WKey × ℚ) (hp : p ∈ wSeed g) : p.1.card = 2 := by
  obtain ⟨j,_,hj⟩ := List.mem_filterMap.mp hp
  let c : Fin 32 := ⟨16+j.val,by omega⟩
  change (if wCoeff g c = 0 then none else some ({(delWord g c).1,c}, (wCoeff g c : ℚ))) = some p at hj
  split at hj
  · contradiction
  · have h := Option.some.inj hj
    subst p
    apply Finset.card_pair
    have hl := (delMate_props g c).2.2.2.1
    have hc : 16 ≤ c.val := by dsimp [c]; omega
    exact fun e => (Nat.not_lt_of_ge hc) (e ▸ hl)

private theorem wInsert_card (a : Fin 32) (k : ℕ) (xs : Col WKey)
    (hx : ∀ p ∈ xs, p.1.card = k) : ∀ p ∈ wInsert a xs, p.1.card = k+1 := by
  induction xs with
  | nil => simp [wInsert]
  | cons p xs ih =>
    rcases p with ⟨s,v⟩
    have ht := ih (fun q hq => hx q (List.mem_cons_of_mem _ hq))
    by_cases ha : a ∈ s
    · simpa only [wInsert,ite_eq_left ha] using ht
    · rw [wInsert,ite_eq_right ha]
      intro q hq
      rcases List.mem_cons.mp hq with rfl|hq
      · exact (Finset.card_insert_of_notMem ha).trans (congrArg (·+1) (hx (s,v) (by simp)))
      · exact ht q hq

theorem wSparse_card (n : ℕ) (g : tailIdx n) : ∀ p ∈ wSparse n g, p.1.card = n+2 := by
  induction n with
  | zero => exact wSeed_card g
  | succ n ih => rcases g with ⟨a,g⟩; exact wInsert_card a _ _ (ih g)

theorem wSparse_outside (n : ℕ) (g : tailIdx n) (r : WKey) (hr : r ∉ Set.range (@wKey (n+2))) :
    coord r (wSparse n g) = 0 := by
  apply coord_of_absent
  intro p hp he
  exact hr ((wKey_range_iff r).2 (he ▸ wSparse_card n g p hp))

theorem wSparse_supported (n : ℕ) (g : tailIdx n) (r : WKey)
    (h : (∑ i ∈ r, weightSlot i) ≠ weightTail n g) : coord r (wSparse n g) = 0 := by
  by_cases hr : r ∈ Set.range (@wKey (n+2))
  · obtain ⟨t,rfl⟩ := hr
    rw [wSparse_coord]; suffices hz : walshZ n g t = 0 by simp [hz]
    by_contra hn
    exact h ((wKey_weight t).trans (weightRow_support n g t hn))
  · exact wSparse_outside n g r hr

/-- Remove entries whose exterior row uses `a`. -/
def wSparseDelete (a : Fin 32) (n : ℕ) (g : tailIdx n) : Col WKey :=
  (wSparse n g).filter fun p => decide (a ∉ p.1)

private theorem coord_key_filter (keep : WKey → Bool) (xs : Col WKey) (r : WKey) :
    coord r (xs.filter fun p => keep p.1) = if keep r then coord r xs else 0 := by
  induction xs with
  | nil => simp [coord]
  | cons p xs ih =>
    rcases p with ⟨s,v⟩
    by_cases h : r = s
    · subst s; cases hk : keep r <;> simp [coord,hk,ih]
    · cases hk : keep s <;> simp [coord,hk,ih,h]

theorem wSparseDelete_coord (a : Fin 32) (n : ℕ) (g : tailIdx n) (r : WKey) :
    coord r (wSparseDelete a n g) = if a ∈ r then 0 else coord r (wSparse n g) := by
  unfold wSparseDelete
  rw [coord_key_filter (fun s => decide (a ∉ s))]
  by_cases h : a ∈ r <;> simp [h]

theorem wSparseDelete_supported (a : Fin 32) (n : ℕ) (g : tailIdx n) (r : WKey)
    (h : (∑ i ∈ r, weightSlot i) ≠ weightTail n g) : coord r (wSparseDelete a n g) = 0 := by
  rw [wSparseDelete_coord,wSparse_supported n g r h,ite_self]

theorem wKey_delLift_avoids {k : ℕ} (u : DelRow k) : 0 ∉ wKey (delLift u) := by
  intro h
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp h
  exact Fin.succ_ne_zero (u i) hi

theorem wKey_delLift_range_iff {k : ℕ} (r : WKey) :
    r ∈ Set.range (fun u : DelRow k => wKey (delLift u)) ↔ r ∈ Set.range (@wKey k) ∧ 0 ∉ r := by
  constructor
  · rintro ⟨u,rfl⟩
    exact ⟨Set.mem_range_self (delLift u),wKey_delLift_avoids u⟩
  · rintro ⟨⟨t,rfl⟩,ha⟩
    have hn (i) : t.val i ≠ 0 := by
      intro hi
      exact ha (hi ▸ Finset.mem_image_of_mem t.val (Finset.mem_univ i))
    exact ⟨delLower t hn,congrArg wKey (delLift_lower t hn)⟩

theorem wSparseDelete_delLift (n : ℕ) (g : tailIdx n) (u : DelRow (n+2)) :
    coord (wKey (delLift u)) (wSparseDelete 0 n g) = (walshZ n g (delLift u) : ℚ) := by
  rw [wSparseDelete_coord,ite_eq_right (wKey_delLift_avoids u),wSparse_coord]

theorem wSparseDelete_outside (n : ℕ) (g : tailIdx n) (r : WKey)
    (hr : r ∉ Set.range (fun u : DelRow (n+2) => wKey (delLift u))) :
    coord r (wSparseDelete 0 n g) = 0 := by
  rw [wSparseDelete_coord]
  split
  · rfl
  · next ha => exact wSparse_outside n g r (fun h => hr ((wKey_delLift_range_iff r).2 ⟨h,ha⟩))
end Spin10InstantonComplex
