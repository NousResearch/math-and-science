import Lemmas.TraceAxisJ
namespace E6InstantonComplex
noncomputable def tfS (p : TFPos) := tfScale p.1 * tfScale p.2
def tfW (p : TFPos) : ℤ := tfWeight p.1 * tfWeight p.2
lemma tfSsq (p : TFPos) : tfS p ^ 2 = (tfW p : ℝ) := by simp [tfS,tfW,mul_pow,tfScale_sq]
lemma tfS_ne (p : TFPos) : tfS p ≠ 0 := mul_ne_zero (dScale_ne _) (dScale_ne _)
private lemma sameScale (i : TFIndex) : tfScale (tfMate i) = tfScale i := congrArg DSp.scale ((by decide +kernel : ∀ i : TFIndex, rcReal (tfMate i) = rcReal i) i)
def tfDelta (p q : TFPos) : ℤ := if p.1=q.1 ∧ p.2=q.2 then 1 else 0
def tfJJ (p : TFPos) : TFPos := (tfMate p.1,tfMate p.2)
def tfBase (p q : TFPos) : ℤ := tfDelta p q - tfSign q.1 * tfSign q.2 * tfDelta p (tfJJ q)
def tfCZ (p q : TFPos) : ℤ := tfCrossZ p.1 p.2 q.1 q.2 + tfSign p.1 * tfSign q.1 * tfCrossZ (tfMate p.1) p.2 (tfMate q.1) q.2
private lemma d0entry (p q : TFPos) : inner ℝ (traceD0 (tfON q)) (tfON p) = 7*(tfBase p q : ℝ) - tfS p*tfS q/128*(tfCZ p q : ℝ) := by
  have hl (x y : TraceTensor) (r : ℝ) : inner ℝ (r • x) y = r * inner ℝ x y := real_inner_smul_left x y r
  have hr (x y : TraceTensor) (r : ℝ) : inner ℝ x (r • y) = r * inner ℝ x y := real_inner_smul_right x y r
  simp only [tfON_ax,traceD0,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.id_apply,LinearMap.add_apply,inner_sub_left,inner_add_left,hl,hr,tfBothJ,LinearMap.comp_apply,LinearMap.adjoint_inner_left traceLeftJ,tfLeftJ,map_smul,tfAxDelta,tfCrossAxis,sameScale]
  unfold tfBase tfDelta tfJJ tfS tfCZ; push_cast; ring
private lemma base_scale (p q : TFPos) : tfS q * (tfBase p q : ℝ) = tfS p * (tfBase p q : ℝ) := by
  rcases p with ⟨i,j⟩; rcases q with ⟨a,b⟩; unfold tfBase tfDelta tfJJ; dsimp only
  by_cases h : i=a ∧ j=b
  · rcases h with ⟨rfl,rfl⟩; rfl
  · by_cases g : i=tfMate a ∧ j=tfMate b
    · rcases g with ⟨rfl,rfl⟩; simp [tfS,sameScale]
    · simp [h,g]
def tfDZ (p q : TFPos) : ℤ := 896*(tfBase p q+tfBase q p) - tfW q * (tfCZ p q + tfCZ q p)
lemma tfD_entry (p q : TFPos) : (256:ℝ) * inner ℝ (traceD (tfON q)) (tfON p) * tfS q = tfS p * (tfDZ p q : ℝ) := by
  rw [traceD,LinearMap.smul_apply,LinearMap.add_apply,real_inner_smul_left,inner_add_left,LinearMap.adjoint_inner_left,real_inner_comm (traceD0 _),d0entry,d0entry]
  unfold tfDZ; push_cast; rw [←tfSsq]; have h := base_scale p q; have h' := (base_scale q p).symm; linarith only [h,h']
end E6InstantonComplex
