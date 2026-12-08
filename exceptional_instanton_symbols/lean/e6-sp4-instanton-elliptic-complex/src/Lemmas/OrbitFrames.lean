import Lemmas.Split
namespace E6Sp4InstantonComplex
/-- Supports, all with coefficient +1, of the four primal input images in manuscript 161. -/
def orbitFrame (m : Fin 42) (i : ℕ) : List ℕ :=
  if m.val < 16 then [2*i + m.val / 2^i % 2]
  else if m.val < 40 then
    let n := m.val - 16
    let (a,b) := blkPairs6.getD (n/4) (0,1)
    let r := (List.range 4).filter (fun k => k != a && k != b)
    if i=a then [2*i,2*b+1] else if i=b then [2*i,2*a+1] else
      [2*i + (if i = r.getD 0 0 then n%2 else n/2%2)]
  else [2*i,2*(i ^^^ (if m.val=40 then 1 else 2))+1]
private def frameWords (m : Fin 42) := (orbitFrame m 0).flatMap fun a => (orbitFrame m 1).flatMap fun b => (orbitFrame m 2).flatMap fun c => (orbitFrame m 3).map fun d => [a,b,c,d]
private def wordSign : List ℕ → ℤ
  | [] => 1
  | a::r => wedge4Sign [a] r * wordSign r
def orbitFrameTerms (m : Fin 42) : List (List ℕ × ℤ) := ((frameWords m).filter fun l => l.Nodup).map fun l => (l.insertionSort (· ≤ ·),wordSign l)
private def doubled : List (List (Fin 42 × ℤ)) := [
[(0,2)],[(8,2)],[(4,2)],[(12,2)],[(2,2)],[(10,2)],[(6,2)],[(14,2)],[(1,2)],[(9,2)],[(5,2)],[(13,2)],[(3,2)],[(11,2)],[(7,2)],[(15,2)],
[(0,2),(12,-2),(36,2)],[(2,2),(14,-2),(38,2)],[(1,2),(13,-2),(37,2)],[(3,2),(15,-2),(39,2)],[(0,2),(10,-2),(32,-2)],[(4,2),(14,-2),(34,-2)],[(1,2),(11,-2),(33,-2)],[(5,2),(15,-2),(35,-2)],[(0,2),(9,-2),(28,2)],[(4,2),(13,-2),(30,2)],[(2,2),(11,-2),(29,2)],[(6,2),(15,-2),(31,2)],[(0,2),(6,-2),(24,2)],[(8,2),(14,-2),(26,2)],[(1,2),(7,-2),(25,2)],[(9,2),(15,-2),(27,2)],[(0,2),(5,-2),(20,-2)],[(8,2),(13,-2),(22,-2)],[(2,2),(7,-2),(21,-2)],[(10,2),(15,-2),(23,-2)],[(0,2),(3,-2),(16,2)],[(8,2),(11,-2),(18,2)],[(4,2),(7,-2),(17,2)],[(12,2),(15,-2),(19,2)],[(0,2),(3,-2),(12,-2),(15,2),(16,2),(19,-2),(36,2),(39,-2),(40,-1),(41,1)],[(0,2),(5,-2),(10,-2),(15,2),(20,-2),(23,2),(32,-2),(35,2),(40,-1),(41,-1)]]
def orbitColumn (m : Fin 42) : List (Fin 42 × ℤ) := doubled.getD m.val []
def orbitCoeff {α : Type} [DecidableEq α] (l : List (α × ℤ)) (a : α) : ℤ := (l.map fun p => if p.1=a then p.2 else 0).sum
def orbitExpandSplit (m : Fin 42) : List (List ℕ × ℤ) := (orbitColumn m).flatMap fun p => (sCol p.1).map fun u => (u.1,p.2*u.2)
private theorem outside {α : Type} [DecidableEq α] (l : List (α × ℤ)) (a : α) (h : a ∉ l.map Prod.fst) : orbitCoeff l a = 0 := by
  induction l with
  | nil => rfl
  | cons p l ih => simp [orbitCoeff, List.mem_cons, not_or] at *; grind
set_option maxHeartbeats 6000000 in
private theorem verifyFrame (m : Fin 42) : ∀ p ∈ (orbitExpandSplit m ++ orbitFrameTerms m), orbitCoeff (orbitExpandSplit m) p.1 = 2 * orbitCoeff (orbitFrameTerms m) p.1 := by fin_cases m <;> decide +kernel
theorem orbit_translate_certificate (m : Fin 42) (s : List ℕ) : orbitCoeff (orbitExpandSplit m) s = 2 * orbitCoeff (orbitFrameTerms m) s := by
  by_cases h : s ∈ (orbitExpandSplit m ++ orbitFrameTerms m).map Prod.fst
  · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
    exact verifyFrame m p hp
  · simp only [List.map_append, List.mem_append, not_or] at h
    rw [outside _ _ h.1, outside _ _ h.2, mul_zero]
end E6Sp4InstantonComplex
