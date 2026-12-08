import Lemmas.DictCartan
namespace E8E7Sp1InstantonComplex.Transport.Dict
private theorem div56 (i : X) : i.val/56 = if tneg i then 1 else 0 := by
  have hi := i.isLt
  by_cases h : 56 ≤ i.val <;> simp [tneg,h] <;> omega
set_option linter.unusedSimpArgs false
theorem spTail : SingleOp 133 ∧ PairOp 134 135 1 := by
  constructor <;> intro i j <;> by_cases h : i.val%56 = j.val%56 <;> cases ht : tneg i <;> cases hu : tneg j <;>
    norm_num [splitOp,e7sp1Complex,div56,ht,hu,h,bne_iff_ne]
end E8E7Sp1InstantonComplex.Transport.Dict
