import Lemmas.DeletedThreeBand0
import Lemmas.DeletedThreeBand1
import Lemmas.DeletedThreeBand2
import Lemmas.DeletedThreeBand3
namespace Spin10InstantonComplex
private def tbl (q : Fin 32) : ℕ := if q.val < 16 then 45 else if q.val = 16 then 39 else if q.val ∈ ([23,27,29,30,31] : List ℕ) then 45 else 41
theorem deletedThree_numeric : (∑ q : Fin 32, ((delBlockZ 0 q).map (fun z : ℤ => (z:ℂ))).rank) = 1394 := by
  let f (q : Fin 32) := SparseRank.rank (dGens.map (dCol q))
  have t0 : ∀ i : Fin 8, f ⟨i.val,by omega⟩ = tbl ⟨i.val,by omega⟩ := fun i => (deletedThree_band0 i).trans ((by decide : ∀ j : Fin 8, 45 = tbl ⟨j.val,by omega⟩) i)
  have t1 : ∀ i : Fin 8, f ⟨8+i.val,by omega⟩ = tbl ⟨8+i.val,by omega⟩ := fun i => (deletedThree_band1 i).trans ((by decide : ∀ j : Fin 8, 45 = tbl ⟨8+j.val,by omega⟩) i)
  have t2 : ∀ i : Fin 8, f ⟨16+i.val,by omega⟩ = tbl ⟨16+i.val,by omega⟩ := fun i => (deletedThree_band2 i).trans ((by decide : ∀ j : Fin 8, ![39,41,41,41,41,41,41,45] j = tbl ⟨16+j.val,by omega⟩) i)
  have t3 : ∀ i : Fin 8, f ⟨24+i.val,by omega⟩ = tbl ⟨24+i.val,by omega⟩ := fun i => (deletedThree_band3 i).trans ((by decide : ∀ j : Fin 8, ![41,41,41,45,41,45,45,45] j = tbl ⟨24+j.val,by omega⟩) i)
  have H (q : Fin 32) : f q = tbl q := by
    rcases q with ⟨n,hn⟩
    by_cases h : n < 8
    · exact t0 ⟨n,h⟩
    by_cases h1 : n < 16
    · convert t1 ⟨n-8,by omega⟩ using 2 <;> apply Fin.ext <;> simp <;> omega
    by_cases h2 : n < 24
    · convert t2 ⟨n-16,by omega⟩ using 2 <;> apply Fin.ext <;> simp <;> omega
    · convert t3 ⟨n-24,by omega⟩ using 2 <;> apply Fin.ext <;> simp <;> omega
  calc _ = ∑ q, f q := Finset.sum_congr rfl fun q _ => deletedCubic_block q
       _ = ∑ q, tbl q := Finset.sum_congr rfl fun q _ => H q
       _ = _ := by decide
end Spin10InstantonComplex
