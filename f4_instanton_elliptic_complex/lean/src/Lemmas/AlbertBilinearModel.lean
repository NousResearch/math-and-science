import Lemmas.RegularRotationFormula
namespace F4InstantonComplex
private theorem dx_add (p q : AC) : DX (p+q) = (DX p).add (DX q) := by
  dsimp only [DX]; rw [Albert.mk.injEq]; refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals first | rfl | (dsimp [Albert.add,toAlbert]; ring)
private theorem dx_smul (r : ℝ) (p : AC) : DX (r • p) = (DX p).smul r := by
  dsimp only [DX]; rw [Albert.mk.injEq]; refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals first | rfl | (dsimp [Albert.smul,toAlbert]; ring)
private theorem ocadd (f g : Octonion) : oconj (f+g) = oconj f + oconj g := by funext i; by_cases h : i=0 <;> simp [h,oconj,add_comm]
private theorem ocsml (r : ℝ) (f : Octonion) : oconj (r • f) = r • oconj f := by funext i; by_cases h : i=0 <;> simp [h,oconj]
private theorem om_add_l (f g h : Octonion) (k : Fin 8) : omul (f+g) h k = omul f h k + omul g h k := by
  simp only [omul,←Finset.sum_add_distrib,Pi.add_apply]; congr 1; funext i; congr 1; funext j; split_ifs <;> ring
private theorem om_add_r (f g h : Octonion) (k : Fin 8) : omul f (g+h) k = omul f g k + omul f h k := by
  simp only [omul,←Finset.sum_add_distrib,Pi.add_apply]; congr 1; funext i; congr 1; funext j; split_ifs <;> ring
private theorem om_smul_l (r : ℝ) (f g : Octonion) (k : Fin 8) : omul (r • f) g k = r * omul f g k := by
  simp only [omul,Finset.mul_sum,Pi.smul_apply,smul_eq_mul]; congr 1; funext i; congr 1; funext j; split_ifs <;> ring
private theorem om_smul_r (r : ℝ) (f g : Octonion) (k : Fin 8) : omul f (r • g) k = r * omul f g k := by
  simp only [omul,Finset.mul_sum,Pi.smul_apply,smul_eq_mul]; congr 1; funext i; congr 1; funext j; split_ifs <;> ring
private theorem jmadd (X Y Z : Albert) : jmul (X.add Y) Z = (jmul X Z).add (jmul Y Z) := by
  dsimp only [Albert.add,jmul]; rw [Albert.mk.injEq]; refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals first | (funext k; simp only [←Pi.add_def,ocadd,om_add_l,om_add_r]; ring) | (simp [odot,add_mul,Finset.sum_add_distrib]; ring)
private theorem jmsmul (r : ℝ) (X Y : Albert) : jmul (X.smul r) Y = (jmul X Y).smul r := by
  dsimp only [Albert.smul,jmul]; rw [Albert.mk.injEq]; refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals first | (funext k; simp only [show ∀ x : Octonion, (fun i => r*x i) = r • x from fun x => rfl, ocsml,om_smul_l,om_smul_r]; ring) | (simp only [odot,mul_assoc,←Finset.mul_sum]; ring)
private theorem cm_add (p q r : AC) : cMul (p+q) r = cMul p r + cMul q r := by
  apply traceCoordinates.symm.injective
  change DX (cMul _ _) = DX (_+_)
  simp only [cMul,DX_EX,dx_add,jmadd]
private theorem cm_smul (a : ℝ) (q r : AC) : cMul (a • q) r = a • cMul q r := by
  apply traceCoordinates.symm.injective
  change DX (cMul _ _) = DX (_ • _)
  simp only [cMul,DX_EX,dx_smul,jmsmul]
private theorem cm_comm (p q : AC) : cMul p q = cMul q p := congrArg EX (product_comm _ _)
noncomputable def coordJordan : AC →ₗ[ℝ] AC →ₗ[ℝ] AC := LinearMap.mk₂ ℝ cMul cm_add cm_smul (by intro m p q; rw [cm_comm m, cm_add, cm_comm p, cm_comm q]) (by intro a p q; rw [cm_comm p, cm_smul, cm_comm q])
noncomputable def certBasis : Module.Basis (Unit ⊕ Fin 26) ℝ AC := (Module.Basis.singleton Unit ℝ).prod (EuclideanSpace.basisFun (Fin 26) ℝ).toBasis
/-- The basis-pair certificate suffices for arbitrary Albert inputs. -/
theorem orbit_product_of_basis (F : OpV) (hf : ∀ i j, liftOp F (cMul (certBasis i) (certBasis j)) = cMul (liftOp F (certBasis i)) (liftOp F (certBasis j))) (p q : AC) : liftOp F (cMul p q) = cMul (liftOp F p) (liftOp F q) := by
  let L : AC →ₗ[ℝ] AC := (LinearMap.id : ℝ →ₗ[ℝ] ℝ).prodMap F.toLinearMap
  have h : coordJordan.compr₂ L = (coordJordan.compl₂ L).comp L := by
    apply certBasis.ext; intro i; apply certBasis.ext; intro j; exact hf i j
  exact DFunLike.congr_fun (DFunLike.congr_fun h p) q
end F4InstantonComplex
