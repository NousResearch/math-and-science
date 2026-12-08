import Lemmas.WeightBlocks
namespace E8So16InstantonComplex
abbrev CubAxis := Fin 128
def cubQ (a b : CubAxis) (g : Fin 120) : ℤ := bSgn (splitMask a) * splitOp g (splitMask a ^^^ 255) (splitMask b)
def cubZ (i j k : CubAxis) (p : Col 1) : ℤ :=
  (if i=p.1 then cubQ j k p.2 else 0) - (if j=p.1 then cubQ i k p.2 else 0) + (if k=p.1 then cubQ i j p.2 else 0)
theorem cubic_entry (t : IncTuple 3) (p : Col 1) : wedgeCol 1 p t = ((cubZ (t.1 0) (t.1 1) (t.1 2) p : ℤ) : ℂ) := by
  obtain ⟨a,g⟩ := p
  simp only [wedgeCol,cwedge,LinearMap.coe_mk,AddHom.coe_mk]
  rw [Fin.sum_univ_three]
  change (-1:ℂ)^0 * axis a (t.1 0) * (cubQ (t.1 1) (t.1 2) g : ℂ) + (-1:ℂ)^1 * axis a (t.1 1) * (cubQ (t.1 0) (t.1 2) g : ℂ) + (-1:ℂ)^2 * axis a (t.1 2) * (cubQ (t.1 0) (t.1 1) g : ℂ) = _
  simp [axis,Pi.single_apply,cubZ]; split_ifs <;> simp_all
end E8So16InstantonComplex
