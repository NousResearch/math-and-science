import Lemmas.WalshWeights
import Lemmas.SparseRankBlocks
namespace Spin10InstantonComplex
abbrev WKey := Finset (Fin 32)
def wKey {k : ℕ} (t : IncTuple k) : WKey := Finset.univ.image t.val
def wDrop {k : ℕ} (t : IncTuple (k+1)) (j : Fin (k+1)) : IncTuple k := ⟨t.val ∘ j.succAbove,t.2.comp (Fin.strictMono_succAbove j)⟩
private theorem wDrop_key {k} (t : IncTuple (k+1)) (j : Fin (k+1)) : wKey (wDrop t j) = (wKey t).erase (t.val j) := by
  have H : Finset.univ.image j.succAbove = Finset.univ.erase j := by ext i; simp
  unfold wKey; change Finset.univ.image (t.val ∘ j.succAbove) = _
  rw [← Finset.image_image,H,Finset.image_erase t.2.injective]
private theorem wKey_nlt {k : ℕ} (t : IncTuple k) (j : Fin k) : ((wKey t).filter (· < t.val j)).card = j.val := by
  rw [wKey,Finset.filter_image,Finset.card_image_of_injective _ t.2.injective]
  have he : Finset.univ.filter (fun i => t.val i < t.val j) = Finset.Iio j := by ext i; simp [t.2.lt_iff_lt]
  rw [he]; simp
private theorem wKey_wedge {k : ℕ} (a : Fin 32) (F : WKey → ℚ) (t : IncTuple (k+1)) : (∑ j : Fin (k+1), (-1:ℚ)^j.val * (if a = t.val j then 1 else 0) * F (wKey (wDrop t j))) = if a ∈ wKey t then (-1:ℚ)^(((wKey t).filter (·<a)).card) * F ((wKey t).erase a) else 0 := by
  by_cases ha : a ∈ wKey t
  · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp ha
    rw [ite_eq_left ha, wKey_nlt,Finset.sum_eq_single j]
    · rw [wDrop_key]; simp
    · intro i _ h; simp [show t.val j ≠ t.val i from fun e => h (t.2.injective e.symm)]
    · simp
  · rw [ite_eq_right ha]; apply Finset.sum_eq_zero; intro i _
    have he : a ≠ t.val i := by rintro rfl; exact ha (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    simp [he]
open SparseRank

def wInsert (a : Fin 32) : Col WKey → Col WKey
  | [] => []
  | (u,v)::xs => if a ∈ u then wInsert a xs else (insert a u, (-1:ℚ)^((u.filter (·<a)).card) * v)::wInsert a xs
private theorem wInsert_coord (a : Fin 32) (t : WKey) (xs : Col WKey) : coord t (wInsert a xs) = if a ∈ t then (-1:ℚ)^((t.filter (·<a)).card) * coord (t.erase a) xs else 0 := by
  induction xs with
  | nil => simp [wInsert,coord]
  | cons p xs ih =>
    rcases p with ⟨u,v⟩
    by_cases au : a ∈ u
    · by_cases at' : a ∈ t
      · have ne : t.erase a ≠ u := fun h => (Finset.notMem_erase a t) (h.symm ▸ au)
        simp [wInsert,au,ih,at',coord,ne]
      · simp [wInsert,au,ih,at']
    · by_cases at' : a ∈ t
      · have iff' : t = insert a u ↔ t.erase a = u := by
          constructor
          · rintro rfl; exact Finset.erase_insert au
          · intro h; rw [← h,Finset.insert_erase at']
        by_cases he : t = insert a u
        · subst t; simp [wInsert,coord,ih,au,Finset.filter_insert,mul_add]
        · simp [wInsert,coord,ih,au,he,at',show t.erase a ≠ u from fun h => he (iff'.2 h)]
      · have he : t ≠ insert a u := fun e => at' (e ▸ Finset.mem_insert_self _ _)
        simp [wInsert,coord,ih,au,he,at']
theorem wInsert_wedge {k : ℕ} (a : Fin 32) (c : Col WKey) (f : IncTuple k → ℤ) (hc : ∀ t, coord (wKey t) c = (f t : ℚ)) (t : IncTuple (k+1)) : coord (wKey t) (wInsert a c) = (wedgeZ k a f t : ℚ) := by
  rw [wInsert_coord,← wKey_wedge a (fun u => coord u c) t]; unfold wedgeZ; push_cast
  apply Finset.sum_congr rfl; intro j _
  rw [hc]; split_ifs <;> simp [wDrop]
end Spin10InstantonComplex
