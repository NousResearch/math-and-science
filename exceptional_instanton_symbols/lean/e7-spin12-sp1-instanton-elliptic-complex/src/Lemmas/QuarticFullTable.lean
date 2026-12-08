import Lemmas.QuarticSum
import Lemmas.InheritMoreRanks
import Lemmas.PackedLarge131
import Lemmas.PackedCentralFull
import Lemmas.PackedHighAll
namespace E7Spin12Sp1InstantonComplex
attribute [local irreducible] qBlock repWt
set_option maxHeartbeats 3000000
open PackedFour
theorem quartic_full_table : ∀ p ∈ fullTable, qcRepRank false p.1 = p.2 := by
  obtain ⟨a,b,c,d,e,f,g,h,i,j,k,l⟩ := medium_full
  obtain ⟨a1,_,a2,_,a3,_,a4,_,a5,_⟩ := qc_root65_batch
  have p := packed_full_75; have q := large_131; have r := qc_equal_signs.1; have s := qc_equal_signs_z0.1
  have t := central_full; have u := high_full_346; have v := high_full_242
  let xs : List (List ℤ × ℕ) := [([-2,2,2,2,2,2,0],30),([-2,2,2,2,2,2,2],15),([0,0,0,0,0,0,0],627),([0,0,0,0,0,0,2],346),([0,0,0,0,0,0,4],16),([0,0,0,0,0,4,0],75),([0,0,0,0,0,4,2],40),([0,0,0,0,2,2,0],242),([0,0,0,0,2,2,2],131),([0,0,0,0,2,2,4],4),([0,0,0,0,4,4,0],8),([0,0,0,0,4,4,2],4),([0,0,0,2,2,4,0],27),([0,0,0,2,2,4,2],14),([0,0,2,2,2,2,0],91),([0,0,2,2,2,2,2],47),([0,0,2,2,2,2,4],1),([0,0,2,2,4,4,0],2),([0,0,2,2,4,4,2],1),([0,2,2,2,2,4,0],9),([0,2,2,2,2,4,2],4),([2,2,2,2,2,2,0],35),([2,2,2,2,2,2,2],15),([2,2,2,2,4,4,0],1)]
  have he : fullTable = xs := by decide +kernel
  intro z hz; rw [he] at hz; simp only [xs,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> assumption
end E7Spin12Sp1InstantonComplex
