import Lemmas.IcoBase
open scoped Classical
noncomputable section

def icoPartDegree {n : ℕ} (G : SimpleGraph (Fin n)) (c : Fin n → Fin 3) (v : Fin n) (i : Fin 3) : ℕ := ((icoPart c i).filter (G.Adj v)).card

private theorem delRoot {n : ℕ} (G : SimpleGraph (Fin n)) (c : Fin n → Fin 3) (v : Fin n) : icoInt G c Finset.univ = icoInt G c (Finset.univ.erase v) + icoPartDegree G c v (c v) := by
  let F (i j : Fin n) : ℝ := if c j = c i ∧ G.Adj i j then 1 else 0
  let T := Finset.univ.erase v
  have split (f : Fin n → ℝ) : (∑ i, f i) = f v + ∑ i ∈ T, f i := (Finset.add_sum_erase _ _ (Finset.mem_univ _)).symm
  have row : (∑ j, F v j) = icoPartDegree G c v (c v) := by simp [F,icoPartDegree,icoPart,Finset.filter_filter,Finset.sum_boole]
  have column : (∑ i ∈ T, F i v) = ∑ j, F v j := by rw [split (F v)]; simp [F,G.adj_comm _ v,eq_comm (a:=c v)]
  have off : (∑ i ∈ T, ∑ j, F i j) = (∑ i ∈ T, F i v) + ∑ i ∈ T, ∑ j ∈ T, F i j := by rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => split (F i)
  unfold icoInt; simp only [← Finset.sum_boole]; change (∑ i, ∑ j, F i j)/2 = (∑ i ∈ T, ∑ j ∈ T, F i j)/2 + _
  rw [split (fun i => ∑ j, F i j),off,column,row]; ring

theorem icoMaxCutLocal {n : ℕ} (G : SimpleGraph (Fin n)) (c : Fin n → Fin 3) (hm : ∀ c', icoInt G c Finset.univ ≤ icoInt G c' Finset.univ) (v : Fin n) (a : Fin 3) : icoPartDegree G c v (c v) ≤ icoPartDegree G c v a := by
  let d (w : Fin n) := if w = v then a else c w
  let T := Finset.univ.erase v
  have eq : icoInt G d T = icoInt G c T := by
    unfold icoInt; congr 1; apply Finset.sum_congr rfl; intro u hu; congr 2; ext w; by_cases eq : w = v
    · subst w; simp [T]
    · simp [d,eq,(Finset.mem_erase.mp hu).1]
  have deg : icoPartDegree G d v (d v) = icoPartDegree G c v a := by
    unfold icoPartDegree; congr 1; ext w; by_cases eq : w = v
    · subst w; simp
    · simp [icoPart,d,eq]
  have comp := hm d; rw [delRoot G c v,delRoot G d v,deg] at comp; change _ + _ ≤ icoInt G d T + _ at comp; rw [eq] at comp; exact_mod_cast (le_of_add_le_add_left comp)
