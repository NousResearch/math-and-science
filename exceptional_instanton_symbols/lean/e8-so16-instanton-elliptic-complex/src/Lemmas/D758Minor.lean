import Lemmas.D758Front
namespace E8So16InstantonComplex.D758
open QuarticSparse
set_option Elab.async false
abbrev gs : Fin 7 → Gen := ![32,59,79,95,107,115,119]
abbrev bs : Fin 7 → Ax := ![64,65,66,68,72,80,96]
abbrev tv : Fin 7 → Fin 4 → Ax := ![![0,64,92,99],![0,65,92,98],![0,66,92,97],![0,68,90,97],![0,72,86,97],![0,78,80,97],![0,78,81,96]]
private lemma binc : ∀ i, (0:Ax) < bs i := by decide +kernel
private def qcol (i : Fin 7) : QuarticColumn := (⟨(0,bs i),binc i⟩,gs i)
private lemma cw : ∀ i, quarticColWeight (qcol i) = w := by decide +kernel
def cs (i : Fin 7) : QuarticFiber w := ⟨qcol i,cw i⟩
private lemma tinc : ∀ i, StrictMono (tv i) := by change ∀ i a b, a < b → tv i a < tv i b; decide +kernel
private def tt (i : Fin 7) : IncTuple 4 := ⟨tv i,tinc i⟩
private lemma tm : ∀ i j, mass (tt i) j = (w j).val := by decide +kernel
def ts (i : Fin 7) : QuarticRow false w := ⟨tt i,Or.inl rfl,tm i⟩
abbrev A := quarticBlockZ false w
abbrev sgn : Fin 7 → ℤ := ![-1,1,1,1,1,-1,1]
theorem diagonal7 : ∀ i j, A (ts i) (cs j) = (if i=j then sgn i else 0) := by decide +kernel
end E8So16InstantonComplex.D758
