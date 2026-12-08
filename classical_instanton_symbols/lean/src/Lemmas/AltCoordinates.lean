import Lemmas.SymbolDefinitions
namespace CartanClassicalInstantonSymbols
theorem covec_surjective {ι : Type*} [Fintype ι] : Function.Surjective (@covec ι _) := by
  classical
  intro w
  let E := AlternatingMap.ofSubsingleton ℝ (ι → ℝ) ℝ (0 : Fin 1)
  let F := E.symm w
  refine ⟨fun i => F (Pi.single i 1), ?_⟩
  apply E.symm.injective
  apply (Pi.basisFun ℝ ι).ext
  intro i
  change dotProduct (fun j => F (Pi.single j 1)) ((Pi.basisFun ℝ ι) i) = F ((Pi.basisFun ℝ ι) i)
  rw [Pi.basisFun_apply, dotProduct_single_one]
end CartanClassicalInstantonSymbols
