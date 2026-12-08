import Lemmas.ScaleReal
import Lemmas.CoordDims
namespace F4Sp3Sp1InstantonComplex
private def lo : Fin 24 → Fin 28 := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,2,2,2,4]
private def hi : Fin 24 → Fin 28 := ![1,2,4,7,8,10,12,14,15,16,18,21,22,24,26,8,10,15,22,24,12,16,26,18]
private def dual : Fin 24 → List (Fin 24 × ℤ) := ![[(7,-1),(23,1)],[(2,1)],[(10,-1)],[(7,-1),(21,1)],[(1,1)],[(9,-1)],[(7,-1),(17,1)],[(0,1)],[(8,-1)],[(20,-1)],[(22,1)],[(6,1)],[(14,-1)],[(16,1)],[(19,-1)],[(5,-1)],[(13,1)],[(15,-1)],[(18,1)],[(4,1)],[(12,-1)],[(7,1),(17,-1),(21,-1),(23,-1)],[(3,-1)],[(11,-1)]]
private def diag : Fin 24 → ℤ := ![2,1,1,2,1,1,2,1,1,2,2,2,2,2,2,2,2,2,2,2,2,2,1,1]
private theorem hlt : ∀ j,lo j < hi j := by decide +kernel
private def tu (i : Fin 24) : IncTuple 2 := ⟨![lo i,hi i], Fin.strictMono_iff_lt_succ.mpr (by intro j; fin_cases j; exact hlt i)⟩
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem hcert : ∀ i g : Fin 24, ((dual i).map (fun p => p.2 * realZ g (lo p.1) (hi p.1))).sum = if g = i then diag i else 0 := by decide +kernel
private noncomputable def F : List (Fin 24 × ℤ) → Form 2 →ₗ[ℝ] ℝ
  | [] => 0
  | (j,z)::l => ((z:ℝ) * (pscale (ix14 (lo j)) * pscale (ix14 (hi j)))) • (EuclideanSpace.proj (𝕜:=ℝ) (tu j)).toLinearMap + F l
private theorem F_spec (l : List (Fin 24 × ℤ)) (g : Fin 24) : F l (realForms g) = (((l.map (fun p => p.2 * realZ g (lo p.1) (hi p.1))).sum : ℤ) : ℝ) := by
  induction l with
  | nil => simp [F]
  | cons p l ih =>
    obtain ⟨j,z⟩ := p
    have H := real_scaled_forms g (tu j)
    change pscale (ix14 (lo j)) * pscale (ix14 (hi j)) * realForms g (tu j) = (realZ g (lo j) (hi j) : ℝ) at H
    simp only [List.map_cons,List.sum_cons,Int.cast_add,Int.cast_mul,F,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,ih]
    congr 1
    change (↑z * _) * realForms g (tu j) = ↑z * _
    rw [mul_assoc,H]
private theorem real_indep : LinearIndependent ℝ realForms := by
  rw [Fintype.linearIndependent_iff]; intro c hc i
  have he := congrArg (F (dual i)) hc
  simp only [map_sum,map_smul,map_zero,F_spec,hcert,apply_ite (fun x : ℤ => (x:ℝ)), Int.cast_zero,smul_eq_mul,mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true] at he
  exact (mul_eq_zero.mp he).resolve_right (by exact_mod_cast (show diag i ≠ 0 from (by decide +kernel : ∀ j,diag j ≠ 0) i))
theorem real_two_dims : Module.finrank ℝ sp3Subspace = 21 ∧ Module.finrank ℝ sp3sp1Subspace = 24 ∧ Module.finrank ℝ Q2 = 354 := by
  have hs : sp3Subspace = Submodule.span ℝ (Set.range (realForms ∘ Fin.castAdd 3)) := by simp [sp3Subspace,realForms,Function.comp_def]
  have ha : sp3sp1Subspace = Submodule.span ℝ (Set.range realForms) := by
    rw [sp3sp1Subspace,sp3Subspace,←Submodule.span_union]; congr 1; ext v; constructor
    · rintro (⟨g,rfl⟩|⟨g,rfl⟩); exact ⟨Fin.castAdd 3 g,Fin.append_left ..⟩; exact ⟨Fin.natAdd 21 g,Fin.append_right ..⟩
    · rintro ⟨g,rfl⟩; induction g using Fin.addCases (m:=21) (n:=3) with
      | left g => exact Or.inl ⟨g,(Fin.append_left ..).symm⟩
      | right g => exact Or.inr ⟨g,(Fin.append_right ..).symm⟩
  have a : Module.finrank ℝ sp3Subspace = 21 := by rw [hs]; exact finrank_span_eq_card (real_indep.comp _ (Fin.castAdd_injective 21 3))
  have b : Module.finrank ℝ sp3sp1Subspace = 24 := by rw [ha]; exact finrank_span_eq_card real_indep
  have hr := sp3sp1Subspace.finrank_add_finrank_orthogonal
  change _ + Module.finrank ℝ Q2 = _ at hr
  rw [b,form_dimensions] at hr; norm_num [Nat.choose] at hr; exact ⟨a,b,by omega⟩
end F4Sp3Sp1InstantonComplex
