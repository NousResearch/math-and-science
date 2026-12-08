import Lemmas.AIIIThreeDuals
namespace CartanClassicalInstantonSymbols
theorem aiiiThree (q : ℕ) (hq : 3 ≤ q) : ∃ ξ : Fin 3 × Fin q × Fin 2 → ℝ, ξ ≠ 0 ∧ HasIndepH3Cocycles (K_AIII 3 q) ξ 5 := by
  let j : Fin q := ⟨0, by omega⟩
  let k : Fin q := ⟨1, by omega⟩
  let l : Fin q := ⟨2, by omega⟩
  refine ⟨aiiiCoord (0:Fin 3) j 0, ?_, aiiiF3 j, aiii_three_cycles j, aiii_three_independent j k l ?_ ?_ ?_⟩
  · intro h; have he := congrFun h (0,j,0); simp [aiiiCoord] at he
  all_goals intro he; have := congrArg Fin.val he; simp [j,k,l] at this
end CartanClassicalInstantonSymbols
