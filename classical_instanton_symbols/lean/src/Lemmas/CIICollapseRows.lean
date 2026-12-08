import Lemmas.CIICollapseGenerators
import Lemmas.CIICollapseDelta
import Lemmas.AIIIThreeCycles
namespace CartanClassicalInstantonSymbols
abbrev CiiCoord (q : ℕ) := Fin (q*4)
def ciiCoordE (q : ℕ) : CiiCoord q ≃ Fin q × Fin 4 := finProdFinEquiv.symm
abbrev CiiTriple (q : ℕ) := CiiCoord q × CiiCoord q × CiiCoord q
def ciiZ3 {q} (p : CiiCoord q) (g : CiiGen q) (v : CiiTriple q) : ℤ :=
  let (a,b,c) := v
  let e := ciiCoordE q
  (if p=a then ciiIntGen g (e b) (e c) else 0) - (if p=b then ciiIntGen g (e a) (e c) else 0) + (if p=c then ciiIntGen g (e a) (e b) else 0)
def ciiFrame3 {q} (v : CiiTriple q) : Fin 3 → Fin q × Fin 4 → ℝ := ![Pi.single (ciiCoordE q v.1) 1,Pi.single (ciiCoordE q v.2.1) 1,Pi.single (ciiCoordE q v.2.2) 1]
private lemma deltaDot {q} (a b : CiiCoord q) : dotProduct (Pi.single (ciiCoordE q a) (1:ℝ)) (Pi.single (ciiCoordE q b) 1) = if a=b then 1 else 0 := by rw [dotProduct_single_one,Pi.single_apply]; simp [eq_comm]
theorem cii_row3 {q} (p : CiiCoord q) (g : CiiGen q) : ∃ w ∈ I3 (K_CII1 q), ∀ v, w (ciiFrame3 v) = (ciiZ3 p g v : ℝ) := by
  obtain ⟨u,hu,he⟩ := cii_collapse_generators g
  refine ⟨wedge1 (Pi.single (ciiCoordE q p) 1) u,Submodule.subset_span ⟨_,u,hu,rfl⟩,?_⟩
  rintro ⟨a,b,c⟩
  let v := ciiFrame3 (a,b,c)
  change wedge1 _ u v = _
  rw [wedge_insert_apply,Fin.sum_univ_three]
  have t0 : (v ∘ (0:Fin 3).succAbove) = ![v 1,v 2] := by funext i; fin_cases i <;> rfl
  have t1 : (v ∘ (1:Fin 3).succAbove) = ![v 0,v 2] := by funext i; fin_cases i <;> rfl
  have t2 : (v ∘ (2:Fin 3).succAbove) = ![v 0,v 1] := by funext i; fin_cases i <;> rfl
  rw [t0,t1,t2,show v 0 = Pi.single (ciiCoordE q a) 1 from rfl,show v 1 = Pi.single (ciiCoordE q b) 1 from rfl,show v 2 = Pi.single (ciiCoordE q c) 1 from rfl,deltaDot,deltaDot,deltaDot,he,he,he]; simp only [ciiZ3]; split_ifs <;> norm_num <;> ring
abbrev CiiQuad (q : ℕ) := CiiCoord q × CiiTriple q
def ciiZ4 {q} (p t : CiiCoord q) (g : CiiGen q) (v : CiiQuad q) : ℤ :=
  let (a,b,c,d) := v
  (if p=a then ciiZ3 t g (b,c,d) else 0) - (if p=b then ciiZ3 t g (a,c,d) else 0) + (if p=c then ciiZ3 t g (a,b,d) else 0) - (if p=d then ciiZ3 t g (a,b,c) else 0)
def ciiFrame4 {q} (v : CiiQuad q) : Fin 4 → Fin q × Fin 4 → ℝ := ![Pi.single (ciiCoordE q v.1) 1,Pi.single (ciiCoordE q v.2.1) 1,Pi.single (ciiCoordE q v.2.2.1) 1,Pi.single (ciiCoordE q v.2.2.2) 1]
theorem cii_row4 {q} (p t : CiiCoord q) (g : CiiGen q) : ∃ w ∈ I4 (K_CII1 q), ∀ v, w (ciiFrame4 v) = (ciiZ4 p t g v : ℝ) := by
  obtain ⟨u,hu,he⟩ := cii_row3 t g
  refine ⟨wedge1 (Pi.single (ciiCoordE q p) 1) u,Submodule.subset_span ⟨_,u,hu,rfl⟩,?_⟩
  rintro ⟨a,b,c,d⟩
  let v := ciiFrame4 (a,b,c,d)
  change wedge1 _ u v = _
  rw [wedge_four_apply]
  change _ * u (ciiFrame3 (b,c,d)) - _ * u (ciiFrame3 (a,c,d)) + _ * u (ciiFrame3 (a,b,d)) - _ * u (ciiFrame3 (a,b,c)) = _
  rw [show v 0 = Pi.single (ciiCoordE q a) 1 from rfl,show v 1 = Pi.single (ciiCoordE q b) 1 from rfl,show v 2 = Pi.single (ciiCoordE q c) 1 from rfl,show v 3 = Pi.single (ciiCoordE q d) 1 from rfl,deltaDot,deltaDot,deltaDot,deltaDot,he,he,he,he]; simp only [ciiZ4]; split_ifs <;> norm_num
end CartanClassicalInstantonSymbols
