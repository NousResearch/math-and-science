import Lemmas.WalshSparseWedge
import Lemmas.DeletedCubic
namespace Spin10InstantonComplex
open SparseRank

def wSeed (g : WG) : Col WKey := (List.finRange 16).filterMap fun j =>
  let c : Fin 32 := ⟨16+j.val,by omega⟩
  if wCoeff g c = 0 then none else some ({(delWord g c).1,c},(wCoeff g c : ℚ))
def wSparse : (n : ℕ) → tailIdx n → Col WKey
  | 0,g => wSeed g
  | n+1,(a,g) => wInsert a (wSparse n g)
private def rawCoeff (g : WG) (r c : Fin 32) : ℤ := if 16 ≤ c.val ∧ r = (delWord g c).1 then wCoeff g c else 0
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
private theorem wSeed_ok : ∀ (g : WG) (r c : Fin 32), r < c → coord ({r,c} : WKey) (wSeed g) = (rawCoeff g r c : ℚ) := by decide +kernel
theorem wSparse_coord (n : ℕ) (g : tailIdx n) (t : IncTuple (n+2)) : coord (wKey t) (wSparse n g) = (walshZ n g t : ℚ) := by
  induction n with
  | zero =>
    have he : wKey t = {t.val 0,t.val 1} := by
      ext a; change a ∈ Finset.univ.image t.val ↔ _
      simp only [Finset.mem_image,Finset.mem_univ,true_and,Finset.mem_insert,Finset.mem_singleton]
      constructor
      · rintro ⟨j,rfl⟩; fin_cases j <;> simp
      · rintro (rfl|rfl)
        · exact ⟨0,rfl⟩
        · exact ⟨1,rfl⟩
    rw [he]; exact wSeed_ok _ _ _ (t.2 (by decide : (0:Fin 2)<1))
  | succ n ih => rcases g with ⟨a,g⟩; exact wInsert_wedge a _ _ (ih g) t
end Spin10InstantonComplex
