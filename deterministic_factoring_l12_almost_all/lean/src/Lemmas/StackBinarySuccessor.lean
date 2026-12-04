import Lemmas.StackCountedLoop
namespace V7.Block.Ripple
abbrev succCmd : Cmd 4 := .seq (.push 1 true) add
theorem succRuns (n : ℕ) : Runs succCmd (mem n.bits [] [] []) (8*n.size+13) (mem (n+1).bits [] [] []) := by
  have p := Runs.exactRun (Exec.push (mem n.bits [] [] []) 1 true)
  change Runs _ _ _ (wr (mem n.bits [] [] []) 1 [true]) at p; rw [wr1] at p
  exact (p.seq (addRuns n 1)).mono (by change 1 + (8*n.size + 7*1 + 5) ≤ _; omega)
noncomputable def succProg := program (by decide : 0 < 4) succCmd
theorem succOutputs (N : ℕ) : ∃ s ≤ 8*N.size+13, stackOutputs succProg N s (N+1) := by
  obtain ⟨s,hs,he⟩ := succRuns N
  have hin : (fun i : Fin 4 => if i.val=0 then N.bits else []) = mem N.bits [] [] [] := by funext i; fin_cases i <;> rfl
  exact ⟨s,hs,compiledOutputs (by decide) succCmd N (N+1) s _ (hin ▸ he) rfl⟩
end V7.Block.Ripple
