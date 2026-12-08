import Lemmas.OrbitSparse
namespace E6Sp4InstantonComplex
set_option maxHeartbeats 6000000
set_option Elab.async false
open Lean Elab Command in
run_cmd do
  for n in [0:42] do
    let v := Syntax.mkNumLit (toString n)
    let id := mkIdent (Name.mkSimple ("trRowPass" ++ toString n))
    elabCommand (← `(theorem $id : ∀ i j : Fin 42, orbitCoeff (orbitRow $v i) j = orbitCoeff (orbitMat $v false j) i := by decide +kernel))
theorem orbit_row_transpose (m i j : Fin 42) : orbitCoeff (orbitRow m i) j = orbitCoeff (orbitMat m false j) i := by
  fin_cases m
  exact trRowPass0 i j
  exact trRowPass1 i j
  exact trRowPass2 i j
  exact trRowPass3 i j
  exact trRowPass4 i j
  exact trRowPass5 i j
  exact trRowPass6 i j
  exact trRowPass7 i j
  exact trRowPass8 i j
  exact trRowPass9 i j
  exact trRowPass10 i j
  exact trRowPass11 i j
  exact trRowPass12 i j
  exact trRowPass13 i j
  exact trRowPass14 i j
  exact trRowPass15 i j
  exact trRowPass16 i j
  exact trRowPass17 i j
  exact trRowPass18 i j
  exact trRowPass19 i j
  exact trRowPass20 i j
  exact trRowPass21 i j
  exact trRowPass22 i j
  exact trRowPass23 i j
  exact trRowPass24 i j
  exact trRowPass25 i j
  exact trRowPass26 i j
  exact trRowPass27 i j
  exact trRowPass28 i j
  exact trRowPass29 i j
  exact trRowPass30 i j
  exact trRowPass31 i j
  exact trRowPass32 i j
  exact trRowPass33 i j
  exact trRowPass34 i j
  exact trRowPass35 i j
  exact trRowPass36 i j
  exact trRowPass37 i j
  exact trRowPass38 i j
  exact trRowPass39 i j
  exact trRowPass40 i j
  exact trRowPass41 i j
end E6Sp4InstantonComplex
