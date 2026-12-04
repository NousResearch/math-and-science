import Lemmas.DiagonalSampleModel
namespace F4InstantonComplex.FrameCert.Diag
def grid {n : ℕ} (C : Matrix (Fin n) (Fin n) ℤ) := List.ofFn (fun i => List.ofFn (C i))
private theorem zipFn {α β γ : Type*} (f : α → β → γ) {n : ℕ} (a : Fin n → α) (b : Fin n → β) : List.zipWith f (List.ofFn a) (List.ofFn b) = List.ofFn (fun i => f (a i) (b i)) := by apply List.ext_getElem <;> simp
private theorem dotFn {n : ℕ} (a b : Fin n → ℤ) : dot (List.ofFn a) (List.ofFn b) = ∑ i, a i*b i := by rw [dot,zipFn,List.sum_ofFn]
private theorem transpos {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (e : n = 1 ∨ n=10 ∨ n=12) : (grid A).transpose = grid A.transpose := by rcases e with rfl|rfl|rfl <;> unfold grid <;> (conv => lhs; cbv) <;> rfl
private theorem gmul {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℤ) (hb : n=1 ∨ n=10 ∨ n=12) : (grid A).map (fun r => (grid B).transpose.map (dot r)) = grid (A*B) := by rw [transpos B hb]; simp only [grid,List.map_ofFn,Function.comp_def,dotFn,Matrix.transpose_apply]; rfl
private theorem gzip {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℤ) (f : ℤ → ℤ → ℤ) : List.zipWith (List.zipWith f) (grid A) (grid B) = grid (fun i j => f (A i j) (B i j)) := by simp only [grid,zipFn]
private theorem gtrace {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : (((grid A).zipIdx.map fun (r,i) => r[i]!).sum) = A.trace := by
  have eqL : ((grid A).zipIdx.map fun (r,i) => r[i]!) = List.ofFn fun i => A i i := by
    apply List.ext_getElem (by simp [grid]); intro i hi hi'; have h : i<n := by simpa using hi'
    simp [grid,List.getElem_map,List.getElem_zipIdx,h]
  rw [eqL,List.sum_ofFn]; rfl
private theorem gmap {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (f : ℤ → ℤ) : (grid A).map (List.map f) = grid (fun i j => f (A i j)) := by simp only [grid,List.map_ofFn,Function.comp_def]
private theorem ginj {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℤ} (e : grid A = grid B) : A=B := by
  ext i j; exact congrFun (List.ofFn_injective (congrFun (List.ofFn_injective e) i)) j
 theorem gzero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (e : (grid A).all (fun r => r.all (· == 0)) = true) : A=0 := by
  ext i j; exact eq_of_beq (List.all_eq_true.mp (List.all_eq_true.mp e (List.ofFn (A i)) (List.mem_ofFn.mpr ⟨i,rfl⟩)) (A i j) (List.mem_ofFn.mpr ⟨j,rfl⟩))
theorem fromChecks {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (a b : ℤ) (hn : n=1 ∨ n=10 ∨ n=12) (e : (let c := grid A; let c2 := c.map fun r => c.transpose.map (dot r); let y := List.zipWith (List.zipWith fun x z => (a+b)*x-z) c c2; let cy := c.map fun r => y.transpose.map (dot r); cy == c.map (List.map fun x => a*b*x) && ((y.zipIdx.map fun (r,i) => r[i]!).sum == 8*a*b)) = true) : A*((a+b) • A-A*A) = (a*b) • A ∧ ((a+b) • A-A*A).trace = 8*a*b := by
  dsimp only at e
  rw [gmul A A hn,gzip] at e
  change ((grid A).map (fun r => (grid ((a+b) • A-A*A)).transpose.map (dot r)) == (grid A).map (List.map fun x => a*b*x) && (((grid ((a+b) • A-A*A)).zipIdx.map fun (r,i) => r[i]!).sum == _)) = true at e
  rw [gmul _ _ hn,gmap,gtrace,Bool.and_eq_true,beq_iff_eq,beq_iff_eq] at e
  exact ⟨ginj e.1,e.2⟩
end F4InstantonComplex.FrameCert.Diag
