import Lemmas.PackedDelB02
import Lemmas.PackedDelB03
import Lemmas.PackedDelB04
import Lemmas.PackedDelB05
import Lemmas.PackedDelB06
namespace E7Spin12Sp1InstantonComplex.PackedFour
set_option Elab.async false
/-- Deleted rank certificates, indexed by representative and rank. -/
def delB : List (List ℤ × ℕ) := delB01 ++ delB02 ++ delB03 ++ delB04 ++ delB05 ++ delB06
theorem delB_audit : delB.length = 50 ∧ (delB.map Prod.fst).Nodup ∧ delB.all (fun p => decide (0 ≤ p.1.getD 6 0 ∧ p.2 ≤ 150)) = true := by decide +kernel
attribute [local irreducible] qBlock repWt delB01 delB02 delB03 delB04 delB05 delB06
theorem delB_spec (k : List ℤ) (n : ℕ) (h : (k,n) ∈ delB) : qcRepRank true k = n := by
  simp only [delB,List.mem_append] at h
  rcases h with ((((h|h)|h)|h)|h)|h
  · exact delB01_spec (k,n) h
  · exact delB02_spec (k,n) h
  · exact delB03_spec (k,n) h
  · exact delB04_spec (k,n) h
  · exact delB05_spec (k,n) h
  · exact delB06_spec (k,n) h
end E7Spin12Sp1InstantonComplex.PackedFour
