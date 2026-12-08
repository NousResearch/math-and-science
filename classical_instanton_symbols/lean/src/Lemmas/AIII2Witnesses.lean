import Lemmas.AIIIColumnGenerator
import Lemmas.BDISymmetricCycles
import Lemmas.AltCoordinates
namespace CartanClassicalInstantonSymbols
noncomputable section
variable {p q : ℕ}
def aiiiFrame (u : Fin p → ℂ) (d : Fin q → ℝ) (s : Fin p × Fin q × Fin 2) : ℝ :=
  if s.2.2 = 0 then (u s.1).re * d s.2.1 else (u s.1).im * d s.2.1
private theorem matrixFrame (u : Fin p → ℂ) (d : Fin q → ℝ) : aiiiMatrix (aiiiFrame u d) = Matrix.vecMulVec u (fun i => (d i : ℂ)) := by
  ext a b; apply Complex.ext <;> simp [aiiiMatrix, aiiiFrame, Matrix.vecMulVec_apply]
private theorem adjFrame (u : Fin p → ℂ) (d : Fin q → ℝ) : (aiiiMatrix (aiiiFrame u d)).conjTranspose = Matrix.vecMulVec (fun i => (d i : ℂ)) (fun r => star (u r)) := by
  rw [matrixFrame]; ext a b; simp [Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]
theorem aiiiFrame_zero (u v : Fin p → ℂ) (d e : Fin q → ℝ) (hu : dotProduct (fun r => star (v r)) u = 0) (hd : dotProduct d e = 0) (ω : Alt (Fin p × Fin q × Fin 2) 2) (hω : ω ∈ K_AIII p q) : ω ![aiiiFrame u d, aiiiFrame v e] = 0 := by
  apply aiii_frame_annihilates _ _ _ _ _ _ _ hω
  · rw [matrixFrame u, adjFrame, Matrix.vecMulVec_mul_vecMulVec]
    have he : dotProduct (fun i => (d i : ℂ)) (fun i => (e i : ℂ)) = 0 := by
      simpa only [dotProduct, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_zero] using congrArg Complex.ofReal hd
    rw [he, zero_smul, Matrix.vecMulVec_zero]
  · rw [adjFrame, matrixFrame, Matrix.vecMulVec_mul_vecMulVec, hu, zero_smul, Matrix.vecMulVec_zero]
def aiiiCoord (r : Fin p) (j : Fin q) (b : Fin 2) : Fin p × Fin q × Fin 2 → ℝ := Pi.single (r,j,b) 1
def aiiiPhase (r : Fin 2) : ℂ := if r = 0 then 1 else Complex.I
private theorem dualH2 {ι : Type*} [Fintype ι] (K : Submodule ℝ (Alt ι 2)) (ξ : ι → ℝ) {m} (f : Fin m → Alt ι 2) (X Y : Fin m → ι → ℝ) (hK : ∀ i w, w ∈ K → w ![X i, Y i] = 0) (hx : ∀ i, dotProduct ξ (X i) = 0) (hy : ∀ i, dotProduct ξ (Y i) = 0) (hc : ∀ i, wedge1 ξ (f i) ∈ I3 K) (hp : ∀ i j, f j ![X i, Y i] = if i=j then 1 else 0) : HasIndepH2Cocycles K ξ m := by
  refine ⟨f, hc, ?_⟩
  intro c h
  obtain ⟨w, hw, _, ⟨a,rfl⟩, he⟩ := Submodule.mem_sup.mp h
  obtain ⟨η,rfl⟩ := covec_surjective a
  funext i
  have h' := DFunLike.congr_fun he ![X i, Y i]
  simpa [sum_apply, hp, hK i _ hw, wedge_pair_apply, hx, hy, mul_ite] using h'.symm
theorem aiiiTwo (q : ℕ) (hq : 3 ≤ q) : ∃ ξ : Fin 2 × Fin q × Fin 2 → ℝ, ξ ≠ 0 ∧ HasIndepH2Cocycles (K_AIII 2 q) ξ 2 := by
  classical
  let j : Fin q := ⟨0, by omega⟩
  let k : Fin q := ⟨1, by omega⟩
  have hjk : j ≠ k := by intro h; have := congrArg Fin.val h; simp [j,k] at this
  let d : Fin q → ℝ := Pi.single j 1 + Pi.single k 1
  let e : Fin q → ℝ := Pi.single j 1 - Pi.single k 1
  have hd : dotProduct d e = 0 := by simp [d,e,hjk, Ne.symm hjk]
  let u : Fin 2 → ℂ := Pi.single 0 Complex.I
  let v (i : Fin 2) : Fin 2 → ℂ := Pi.single 1 (aiiiPhase i)
  let ξ := aiiiCoord (0:Fin 2) j 0
  let y := aiiiCoord (0:Fin 2) j 1
  let t (i : Fin 2) := aiiiCoord (1:Fin 2) j i
  let f (i : Fin 2) := wedge1 y (covec (t i))
  let L := wedge1 ξ (covec y) + wedge1 (t 0) (covec (t 1))
  have hL : L ∈ K_AIII 2 q := by simpa [L,ξ,y,t,aiiiCoord,Fin.sum_univ_two] using aiii_column_generator 2 q j
  refine ⟨ξ, ?_, dualH2 _ _ f (fun _ => aiiiFrame u d) (fun i => aiiiFrame (v i) e) ?_ ?_ ?_ ?_ ?_⟩
  · intro h; have he := congrFun h (0,j,0); simp [ξ,aiiiCoord] at he
  · intro i w hw
    apply aiiiFrame_zero _ _ _ _ _ hd _ hw
    simp [dotProduct, u,v,Pi.single_apply]
  · intro i; simp [ξ,aiiiCoord,single_dotProduct,aiiiFrame,u]
  · intro i; simp [ξ,aiiiCoord,single_dotProduct,aiiiFrame,v]
  · intro i
    have H : wedge1 ξ (f i) = wedge1 (t i) L := by
      have hi : i = 0 ∨ i = 1 := by omega
      rcases hi with rfl | rfl <;> ext z <;> simp only [f,L,map_add,add_apply,wedge_triple_apply] <;> ring
    rw [H]; exact Submodule.subset_span ⟨_,_,hL,rfl⟩
  · intro i l
    fin_cases i <;> fin_cases l <;> simp [f,y,t,aiiiCoord,wedge_pair_apply,single_dotProduct, aiiiFrame, u,v,d,e,aiiiPhase,hjk]
end
end CartanClassicalInstantonSymbols
