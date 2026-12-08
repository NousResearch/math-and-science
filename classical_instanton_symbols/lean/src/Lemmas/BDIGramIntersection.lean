import Lemmas.BDISymmetricCycles
import Lemmas.BDIMinor
import Lemmas.PairShuffle

namespace CartanClassicalInstantonSymbols

private def bcoord {q : ℕ} (x y : Fin 2 × Fin q) : Alt (Fin 2 × Fin q) 2 →ₗ[ℝ] ℝ where
  toFun w := w ![Pi.single x 1, Pi.single y 1]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem bcW {q : ℕ} (x y : Fin 2 × Fin q) (ξ η : Fin 2 × Fin q → ℝ) :
    bcoord x y (wedge1 ξ (covec η)) = ξ x * η y - ξ y * η x := by
  change wedge1 ξ (covec η) _ = _
  rw [wedge_pair_apply]
  simp

/-- The diagonal blocks of an isotropy form coincide, and its mixed block is scalar. -/
private theorem bgen {q : ℕ} (w : Alt (Fin 2 × Fin q) 2) (hw : w ∈ K_BDI2 q) :
    ∃ k : ℝ, (∀ i j : Fin q, bcoord (0,i) (0,j) w = bcoord (1,i) (1,j) w) ∧
      ∀ i j : Fin q, bcoord (0,i) (1,j) w = if i=j then k else 0 := by
  classical
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨T,hs,rfl,A,B,hA,hB,hT⟩ := hw
    have ev (r s : Fin 2) (i j : Fin q) : bcoord (r,i) (s,j) (twoFormOfSkew T hs) =
        (if j=i then A s r else 0) - (if s=r then B i j else 0) := by
      change dotProduct (T (Pi.single (r,i) 1)) (Pi.single (s,j) 1) = _
      rw [dotProduct_single_one, hT]
      simp [Pi.single_apply, Prod.mk.injEq, ite_and, mul_ite, ite_mul]
    have diag (r : Fin 2) : A r r = 0 := by
      have h := congrArg (fun m : Matrix (Fin 2) (Fin 2) ℝ => m r r) hA
      change A r r = -A r r at h
      linarith
    refine ⟨A 1 0, ?_, ?_⟩
    · intro i j
      simp [ev, diag]
    · intro i j
      simp [ev, eq_comm]
  | zero => exact ⟨0, by simp, by simp⟩
  | add w z _ _ hw hz =>
    obtain ⟨k,hk,hk'⟩ := hw
    obtain ⟨l,hl,hl'⟩ := hz
    exact ⟨k+l, by simp [hk,hl], by intro i j; by_cases h : i=j <;> simp [hk',hl',h]⟩
  | smul a w _ hw =>
    obtain ⟨k,hk,hk'⟩ := hw
    exact ⟨a*k, by simp [hk], by intro i j; by_cases h : i=j <;> simp [hk', h, smul_eq_mul]⟩

private theorem bcM {q : ℕ} (M : Sym2 (Fin q) → ℝ) (i j : Fin q) :
    (∀ r : Fin 2, bcoord (r,i) (r,j) (bdiMixed q M) = 0) ∧
      bcoord (0,i) (1,j) (bdiMixed q M) = M (Sym2.mk i j) := by
  classical
  constructor
  · intro r
    fin_cases r <;> simp [bdiMixed, LinearMap.sum_apply, bcW, Pi.single_apply, Prod.mk.injEq]
  · simp [bdiMixed, LinearMap.sum_apply, bcW, Pi.single_apply, Prod.mk.injEq, mul_ite]

private noncomputable def bdId {q : ℕ} : Sym2 (Fin q) → ℝ :=
  Sym2.lift ⟨fun i j => if i=j then 1 else 0, fun i j => by simp [eq_comm]⟩

private noncomputable def bdGram {q : ℕ} (ξ : Fin 2 × Fin q → ℝ) : Sym2 (Fin q) → ℝ :=
  Sym2.lift ⟨fun i j => ξ (0,i)*ξ (0,j) + ξ (1,i)*ξ (1,j), fun i j => by ring⟩

private noncomputable def bdPencil {q : ℕ} (ξ : Fin 2 × Fin q → ℝ) : ℝ × ℝ →ₗ[ℝ] (Sym2 (Fin q) → ℝ) :=
  (LinearMap.fst ℝ ℝ ℝ).smulRight bdId + (LinearMap.snd ℝ ℝ ℝ).smulRight (bdGram ξ)

theorem bdi_kernel_bound (q : ℕ) (hq : 3 ≤ q) (ξ : Fin 2 × Fin q → ℝ) (hξ : ξ ≠ 0) : Module.finrank ℝ (LinearMap.ker (((I2 (K_BDI2 q) ⊔ LinearMap.range (@wedge1 _ _ 1 ξ)).mkQ).comp (bdiMixed q))) ≤ 2 := by
  classical
  have hn : ∃ t : Fin q, ξ (0,t) ≠ 0 ∨ ξ (1,t) ≠ 0 := by
    by_contra! h
    apply hξ
    funext ⟨r,t⟩
    fin_cases r
    · exact (h t).1
    · exact (h t).2
  apply le_trans (Submodule.finrank_mono (t := LinearMap.range (bdPencil ξ)) ?_)
  · simpa [Module.finrank_prod] using (bdPencil ξ).finrank_range_le
  intro M hM
  rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_sup] at hM
  obtain ⟨w, hw, _, ⟨α,rfl⟩, heq⟩ := hM
  obtain ⟨η, rfl⟩ : ∃ η, covec η = α := by
    let f := α.toMultilinearMap.toLinearMap 0 (0 : Fin 1)
    refine ⟨fun i => f (Pi.single i 1), ?_⟩
    ext z
    have h : f (z 0) = α z := by
      change α (Function.update 0 0 (z 0)) = α z
      congr 1
      funext j
      fin_cases j
      simp
    rw [covec_apply, ← h]
    change ∑ i, f (Pi.single i 1) * z 0 i = f (z 0)
    conv_rhs => rw [pi_eq_sum_univ' (z 0), map_sum]
    simp [mul_comm]
  obtain ⟨k, hsame, hcross⟩ := bgen w hw
  have ev (x y : Fin 2 × Fin q) := congrArg (bcoord x y) heq
  have diag (r : Fin 2) (i j : Fin q) : bcoord (r,i) (r,j) w + (ξ (r,i)*η (r,j) - ξ (r,j)*η (r,i)) = 0 := by
    simpa only [map_add, bcW, (bcM M i j).1 r] using ev (r,i) (r,j)
  have mix (i j : Fin q) : (if i=j then k else 0) + (ξ (0,i)*η (1,j) - ξ (1,j)*η (0,i)) = M (Sym2.mk i j) := by
    simpa only [map_add, bcW, hcross, (bcM M i j).2] using ev (0,i) (1,j)
  obtain ⟨u,v,hu,hv⟩ := bdi_minor_pivot (fun i => ξ (0,i)) (fun i => ξ (1,i)) (fun i => η (0,i)) (fun i => η (1,i)) hn (by
    intro i j
    linarith only [diag 0 i j, diag 1 i j, hsame i j]) (by
    intro i j
    have h := mix j i
    have hij : (if j=i then k else 0) = (if i=j then k else 0) := by
      by_cases e : i=j
      · subst j; rfl
      · simp [e, Ne.symm e]
    rw [@Sym2.eq_swap _ j i, hij] at h
    linarith only [mix i j,h])
  refine ⟨(k,v), ?_⟩
  funext p
  induction p using Sym2.inductionOn with
  | _ i j =>
    change k * (if i=j then 1 else 0) + v*(ξ (0,i)*ξ (0,j) + ξ (1,i)*ξ (1,j)) = _
    rw [← mix i j, hu i, hv j]
    split_ifs <;> ring

end CartanClassicalInstantonSymbols
