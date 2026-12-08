import Lemmas.QuaternionRowOrbit
namespace CartanClassicalInstantonSymbols
open scoped Quaternion Matrix
open Matrix
noncomputable def ciiAction {q : ℕ} (a : ℍ) (B : Matrix (Fin q) (Fin q) ℍ) (x : Fin q × Fin 4 → ℝ) : Fin q × Fin 4 → ℝ := (rowPack _).symm (a • (rowPack _ x) - rowPack _ x ᵥ* B)
noncomputable def ciiActionL {q : ℕ} (a : ℍ) (B : Matrix (Fin q) (Fin q) ℍ) : (Fin q × Fin 4 → ℝ) →ₗ[ℝ] (Fin q × Fin 4 → ℝ) where
  toFun := ciiAction a B
  map_add' x y := by unfold ciiAction; rw [map_add,smul_add,add_vecMul,add_sub_add_comm,map_add]
  map_smul' r x := by unfold ciiAction; rw [map_smul,smul_comm a r,smul_vecMul,← smul_sub,map_smul]; rfl
private lemma ciiAction_add {q : ℕ} (a b : ℍ) (B C : Matrix (Fin q) (Fin q) ℍ) (x) : ciiAction (a+b) (B+C) x = ciiAction a B x + ciiAction b C x := by
  unfold ciiAction; rw [add_smul,vecMul_add,add_sub_add_comm,map_add]
private lemma ciiAction_smul {q : ℕ} (r : ℝ) (a : ℍ) (B : Matrix (Fin q) (Fin q) ℍ) (x) : ciiAction (r • a) (r • B) x = r • ciiAction a B x := by
  unfold ciiAction; rw [vecMul_smul,smul_assoc,← smul_sub,map_smul]
theorem cii_mem_iff_action {q : ℕ} (w : Alt (Fin q × Fin 4) 2) : w ∈ K_CII1 q ↔ ∃ (a : ℍ) (B : Matrix (Fin q) (Fin q) ℍ), star a = -a ∧ star B = -B ∧ ∀ x y, w ![x,y] = dotProduct (ciiAction a B x) y := by
  constructor
  · intro hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨T,hs,rfl,a,B,ha,hB,hT⟩ := hw
      refine ⟨a,B,ha,Matrix.ext hB,?_⟩
      intro x y
      have he : T x = ciiAction a B x := by
        apply (rowPack _).injective
        rw [ciiAction,LinearEquiv.apply_symm_apply]
        funext i; obtain ⟨A,B,C,D⟩ := hT x i; exact Quaternion.ext _ _ A B C D
      change dotProduct (T x) y = _
      rw [he]
    | zero => exact ⟨0,0,by simp,by simp,by simp [ciiAction]⟩
    | add w z _ _ hw hz =>
      obtain ⟨a,B,ha,hB,hw⟩ := hw; obtain ⟨b,C,hb,hC,hz⟩ := hz
      exact ⟨a+b,B+C,by simp [ha,hb,add_comm],by simp [hB,hC,add_comm],by simp [ciiAction_add,hw,hz,add_dotProduct]⟩
    | smul r w _ hw =>
      obtain ⟨a,B,ha,hB,hw⟩ := hw
      refine ⟨r • a,r • B,by simp [ha],?_,by simp [ciiAction_smul,hw,smul_dotProduct]⟩
      apply Matrix.ext; intro i j
      change star (r • B j i) = -(r • B i j)
      have hb : star (B j i) = -B i j := congrFun (congrFun hB i) j
      simp [hb]
  · rintro ⟨a,B,ha,hB,h⟩
    let T := ciiActionL a B
    have hs (x y) : dotProduct (T x) y = -dotProduct x (T y) := by
      change dotProduct (ciiAction _ _ x) y = -dotProduct x (ciiAction _ _ y)
      rw [dotProduct_comm x, ← h, ← h]
      have sw := w.map_swap ![y,x] (show (0:Fin 2) ≠ 1 by decide)
      have he : (![y,x] ∘ ⇑(Equiv.swap (0:Fin 2) 1)) = ![x,y] := by funext i; fin_cases i <;> simp
      rwa [he] at sw
    refine Submodule.subset_span ⟨T,hs,?_,a,B,ha,(fun i j => congrFun (congrFun hB i) j),?_⟩
    · ext v
      have he : ![v 0,v 1] = v := by funext i; fin_cases i <;> rfl
      change w v = dotProduct (ciiAction a B (v 0)) (v 1)
      simpa only [he] using h (v 0) (v 1)
    · intro x i
      have he : rowPack _ (T x) = a • rowPack _ x - rowPack _ x ᵥ* B := (rowPack _).apply_symm_apply _
      have hi := congrFun he i
      exact ⟨congrArg QuaternionAlgebra.re hi, congrArg QuaternionAlgebra.imI hi, congrArg QuaternionAlgebra.imJ hi, congrArg QuaternionAlgebra.imK hi⟩
end CartanClassicalInstantonSymbols
