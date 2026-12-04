import Lemmas.StackBlockFrame
namespace V7.Block
variable {k : ℕ}
def fan (t i j : Fin k) : Cmd k := .loop true t ((Cmd.push i false).seq (.push j false)) ((Cmd.push i true).seq (.push j true))
theorem fanRuns (t i j : Fin k) (hti : t ≠ i) (htj : t ≠ j) (hij : i ≠ j) (m : Mem k) : Runs (fan t i j) m (3*(m t).length+1) (wr (wr (wr m i ((m t).reverse ++ m i)) j ((m t).reverse ++ m j)) t []) := by
  let S := fun (bs a : List Bool) => wr (wr (wr m i (a ++ m i)) j (a ++ m j)) t bs
  have h := scanFold t ((Cmd.push i false).seq (.push j false)) ((Cmd.push i true).seq (.push j true)) S (fun a b => b::a) 2 (by simp [S,wr]) (by
    intro b bs a
    have hb : pick b ((Cmd.push i false).seq (.push j false)) ((Cmd.push i true).seq (.push j true)) = (Cmd.push i b).seq (.push j b) := by cases b <;> rfl
    have he : Function.update (S (b::bs) a) t bs = S bs a := by simp [S,wr,Function.update_idem]
    rw [hb,he]
    have hi : S bs a i = a ++ m i := by simp [S,wr,hij,hti.symm]
    have hj : (wr (S bs a) i (b :: S bs a i)) j = a ++ m j := by simp [S,wr,hij.symm,htj.symm]
    have H := (Runs.exactRun (Exec.push (S bs a) i b)).seq (Runs.exactRun (Exec.push _ j b))
    have E : wr (wr (S bs a) i (b :: S bs a i)) j (b :: (wr (S bs a) i (b :: S bs a i)) j) = S bs (b::a) := by
      rw [hj,hi]; funext z; by_cases zi : z=i <;> by_cases zj : z=j <;> by_cases zt : z=t <;> simp_all [S,wr,Function.update_apply]
    exact E ▸ H) (m t) []
  have he : S (m t) [] = m := by funext z; by_cases zi : z=i <;> by_cases zj : z=j <;> by_cases zt : z=t <;> simp_all [S,wr]
  rw [he] at h; simpa [S,fan] using h
def copy (i j t : Fin k) : Cmd k := (transfer i t).seq (fan t i j)
theorem copyRuns (i j t : Fin k) (hij : i ≠ j) (hit : i ≠ t) (hjt : j ≠ t) (m : Mem k) (ht : m t = []) : Runs (copy i j t) m (5*(m i).length+2) (wr m j (m i ++ m j)) := by
  let n := wr (wr m t (m i).reverse) i []
  have e : Runs (transfer i t) m (2*(m i).length+1) n := by simpa [n,ht] using transferRuns i t hit m
  have g := fanRuns t i j hit.symm hjt.symm hij n
  have ti : n t = (m i).reverse := by simp [n,wr,hit.symm]
  have ni : n i = [] := by simp [n,wr]
  have nj : n j = m j := by simp [n,wr,hjt,hij.symm]
  rw [ti,ni,nj] at g; simp only [List.length_reverse,List.reverse_reverse,List.append_nil] at g
  have E : wr (wr (wr n i (m i)) j (m i ++ m j)) t [] = wr m j (m i ++ m j) := by
    funext z; by_cases zi : z=i <;> by_cases zj : z=j <;> by_cases zt : z=t <;> simp_all [n,wr,Function.update_apply]
  rw [E] at g; exact (e.seq g).mono (by omega)
end V7.Block
