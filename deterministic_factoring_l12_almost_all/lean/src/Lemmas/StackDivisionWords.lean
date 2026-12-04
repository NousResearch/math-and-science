import Lemmas.StackBinarySubtraction
namespace V7.Block.Division
variable {k : ℕ}
abbrev fork (i j l : Fin k) : Cmd k := .loop true i (.seq (.push j false) (.push l false)) (.seq (.push j true) (.push l true))
theorem forkRuns (i j l : Fin k) (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) (m : Mem k) (hj : m j = []) (hl : m l = []) : Runs (fork i j l) m (3*(m i).length+1) (wr (wr (wr m j (m i).reverse) l (m i).reverse) i []) := by
  let S := fun (bs a : List Bool) => wr (wr (wr m j a) l a) i bs
  have W (bs a : List Bool) (b : Bool) : Runs (.seq (.push j b) (.push l b)) (S bs a) 2 (S bs (b::a)) := by
    have gj : S bs a j = a := by simp [S,wr,Function.update_of_ne hij.symm,Function.update_of_ne hjl]
    have gl : wr (S bs a) j (b::a) l = a := by simp [S,wr,Function.update_of_ne hjl.symm,Function.update_of_ne hil.symm]
    have A := Runs.exactRun (Exec.push (S bs a) j b)
    have B := Runs.exactRun (Exec.push (wr (S bs a) j (b::a)) l b)
    rw [gj] at A; rw [gl] at B
    convert A.seq B using 1
    funext t; by_cases ti : t = i <;> by_cases tj : t = j <;> by_cases tl : t = l <;> simp_all [S,wr,Function.update_apply]
  have h := scanFold i (.seq (.push j false) (.push l false)) (.seq (.push j true) (.push l true)) S (fun a b => b::a) 2 (by simp [S,wr]) (by intro b bs a; simp only [S,wr,Function.update_idem]; cases b <;> exact W ..) (m i) []
  have init : S (m i) [] = m := by funext t; by_cases ti : t = i <;> by_cases tj : t = j <;> by_cases tl : t = l <;> simp_all [S,wr,Function.update_apply]
  rw [init] at h; simpa [S,wr] using h
abbrev clone (i j t : Fin k) := Cmd.seq (transfer i t) (fork t i j)
theorem cloneRuns (i j t : Fin k) (hij : i ≠ j) (hit : i ≠ t) (hjt : j ≠ t) (m : Mem k) (hj : m j = []) (ht : m t = []) : Runs (clone i j t) m (5*(m i).length+2) (wr m j (m i)) := by
  let n := wr (wr m t (m i).reverse) i []
  have A : Runs (transfer i t) m (2*(m i).length+1) n := by simpa [n,ht] using transferRuns i t hit m
  have nt : n t = (m i).reverse := by simp [n,wr,Function.update_of_ne hit.symm]
  have B := forkRuns t i j hit.symm hjt.symm hij n (by simp [n,wr]) (by simp [n,wr,Function.update_of_ne hij.symm,Function.update_of_ne hjt,hj])
  rw [nt,List.length_reverse,List.reverse_reverse] at B
  have eqn : wr (wr (wr n i (m i)) j (m i)) t [] = wr m j (m i) := by
    funext u; by_cases hi : u = i <;> by_cases h : u = j <;> by_cases h' : u = t <;> simp_all [n,wr,Function.update_apply]
  rw [eqn] at B; exact (A.seq B).mono (by omega)
abbrev move (i j t : Fin k) := Cmd.seq (transfer i t) (transfer t j)
theorem moveRuns (i j t : Fin k) (hij : i ≠ j) (hit : i ≠ t) (hjt : j ≠ t) (m : Mem k) (hj : m j = []) (ht : m t = []) : Runs (move i j t) m (4*(m i).length+2) (wr (wr m i []) j (m i)) := by
  let n := wr (wr m t (m i).reverse) i []
  have A : Runs (transfer i t) m (2*(m i).length+1) n := by simpa [n,ht] using transferRuns i t hit m
  have nt : n t = (m i).reverse := by simp [n,wr,Function.update_of_ne hit.symm]
  have nj : n j = [] := by simp [n,wr,Function.update_of_ne hij.symm,Function.update_of_ne hjt,hj]
  have B := transferRuns t j hjt.symm n
  rw [nt,nj,List.length_reverse,List.reverse_reverse,List.append_nil] at B
  have eqn : wr (wr n j (m i)) t [] = wr (wr m i []) j (m i) := by
    funext u; by_cases hi : u = i <;> by_cases h : u = j <;> by_cases h' : u = t <;> simp_all [n,wr,Function.update_apply]
  rw [eqn] at B; exact (A.seq B).mono (by omega)
end V7.Block.Division
