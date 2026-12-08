import Lemmas.OrbitSparse
namespace E6Sp4InstantonComplex
set_option maxHeartbeats 6000000
set_option Elab.async false
open Lean Elab Command in
run_cmd do
  for n in [0:42] do
    let v := Syntax.mkNumLit (toString n)
    let id := mkIdent (Name.mkSimple ("mgPass" ++ toString n))
    elabCommand (← `(theorem $id : ∀ g, orbitCheck $v g := by unfold orbitCheck; decide +kernel))
theorem orbit_all_checks (m : Fin 42) (g : Fin 36) (p : Fin 42 × Fin 42) : orbitCoeff (orbitLHS m g) p = orbitCoeff (orbitRHS m g) p := by
  apply orbitCheck_sound
  fin_cases m
  exact mgPass0 g
  exact mgPass1 g
  exact mgPass2 g
  exact mgPass3 g
  exact mgPass4 g
  exact mgPass5 g
  exact mgPass6 g
  exact mgPass7 g
  exact mgPass8 g
  exact mgPass9 g
  exact mgPass10 g
  exact mgPass11 g
  exact mgPass12 g
  exact mgPass13 g
  exact mgPass14 g
  exact mgPass15 g
  exact mgPass16 g
  exact mgPass17 g
  exact mgPass18 g
  exact mgPass19 g
  exact mgPass20 g
  exact mgPass21 g
  exact mgPass22 g
  exact mgPass23 g
  exact mgPass24 g
  exact mgPass25 g
  exact mgPass26 g
  exact mgPass27 g
  exact mgPass28 g
  exact mgPass29 g
  exact mgPass30 g
  exact mgPass31 g
  exact mgPass32 g
  exact mgPass33 g
  exact mgPass34 g
  exact mgPass35 g
  exact mgPass36 g
  exact mgPass37 g
  exact mgPass38 g
  exact mgPass39 g
  exact mgPass40 g
  exact mgPass41 g
end E6Sp4InstantonComplex
